"""Verify first-cap equilateral optimality on a rational activation interval.

Run with Python and SymPy plus Node.js. Example ranges are 0.49 0.51,
0.89999 0.90001 --upper-hinge, 0.77147 0.77151 --cross-hinge,
and 0.73499 0.73501 --row-efficiency.
A slab is only accepted after every local and exterior check.
"""

import argparse
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as Q
from itertools import product
from math import comb, ceil, isqrt
import json
from pathlib import Path
import subprocess
import tempfile
import sympy as sp

from verify_four_line_local_switch import Interval, ldlt


class Uncertified(Exception):
    """The chosen interval bound did not close."""


U,V,B,q=sp.symbols("u v b q")
ROW=(U,V,B)
SHAPE=(U,V,B,q)
PAIR=(B,q)
ZERO=Interval.point(Q(0))


def row_moments(hinge_u,hinge_v):
    def raw(m):
        moment=[1]+[q/sp.Integer(i+1) for i in range(1,m+1)]
        return sum(comb(m,j)*comb(j,k)*B**(m-j)*(-U)**k*(-V)**(j-k)*moment[k]*moment[j-k]
                   for j in range(m+1) for k in range(j+1))
    def positive(m):
        single_u = B**(m+1)
        single_v = single_u
        double = B**(m+2)
        if hinge_u:
            single_u -= (B-U)**(m+1)
            double -= (B-U)**(m+2)
        if hinge_v:
            single_v -= (B-V)**(m+1)
            double -= (B-V)**(m+2)
        return ((1-q)**2*B**m +(1-q)*q*(single_u/U+single_v/V)/(m+1)
                + q*q*double/((m+1)*(m+2)*U*V))
    J=raw(3)-positive(3)
    H=(1-q)*positive(2)+q*(sp.Rational(1,3)+raw(1)+raw(2)+J/3)
    C=q*(sp.Rational(1,3)+raw(1)/2-J/6)
    return H,C


def to_poly(expr, variables):
    poly=sp.Poly(expr,*variables)
    return {powers:Q(value) for powers,value in poly.terms() if value}


def rational(expr,variables):
    num,den=sp.fraction(sp.cancel(expr))
    return to_poly(num,variables),to_poly(den,variables)


def recenter(poly, center):
    for axis, midpoint in enumerate(center):
        if not midpoint or not poly:
            continue
        degree=max(powers[axis] for powers in poly)
        powers_of_midpoint=[midpoint**k for k in range(degree+1)]
        basis=[tuple(comb(e,k)*powers_of_midpoint[e-k] for k in range(e+1))
               for e in range(degree+1)]
        result={}
        for powers,coefficient in poly.items():
            for power,weight in enumerate(basis[powers[axis]]):
                key=powers[:axis]+(power,)+powers[axis+1:]
                result[key]=result.get(key,Q(0))+weight*coefficient
        poly={powers:coefficient for powers,coefficient in result.items() if coefficient}
    return poly


def recenter_ratio(pair, center):
    return tuple(recenter(poly,center) for poly in pair)


def tilt_centered_poly(poly, slope):
    """Replace the centered bias by w + slope*(u + v)."""
    result={}
    for (u,v,b,q), coefficient in poly.items():
        for i in range(b+1):
            for j in range(b-i+1):
                key=(u+i,v+j,b-i-j,q)
                term=coefficient*comb(b,i)*comb(b-i,j)*slope**(i+j)
                result[key]=result.get(key,Q(0))+term
    return {key:coefficient for key,coefficient in result.items() if coefficient}


class Evaluation:
    def __init__(self, intervals):
        self.intervals = intervals
        self.powers={}

    def power(self,i,k):
        a=(i,k)
        if a not in self.powers:
            self.powers[a]=self.intervals[i]**k
        return self.powers[a]

    def poly(self, coefficients):
        result=ZERO
        for powers,coefficient in coefficients.items():
            term=Interval.point(coefficient)
            for i,k in enumerate(powers):
                if k:
                    term*=self.power(i,k)
            result+=term
        return result

    def ratio(self,pair):
        return self.poly(pair[0])/self.poly(pair[1])


def exact_polynomial(poly,point):
    return sum(c * product_of([x**k for x,k in zip(point,powers)]) for powers,c in poly.items())


def product_of(xs):
    z=Q(1)
    for x in xs:z*=x
    return z


def center_models(H,C,row_efficiency):
    gain = C*C/H
    mid = {U:sp.Rational(1,2),V:sp.Rational(1,2)}
    H0,C0 = H.subs(mid),C.subs(mid)
    A = gain.subs(mid)
    factor = -sp.Rational(9,4) if row_efficiency else sp.Rational(1,2)
    K = (factor*gain.diff(U)).subs(mid)
    stationary = sp.expand(2*C0.diff(B)*H0-C0*H0.diff(B))
    models = {"A":A,"K":K,"Aq":A.diff(q),"Kq":K.diff(q),"Kb":K.diff(B),
              "sq":stationary.diff(q),"sb":stationary.diff(B)}
    return to_poly(stationary,PAIR),{name:rational(expr,PAIR) for name,expr in models.items()}


def moment_derivatives(H,C,reference):
    models={
        (tag,order,i,j):rational(sp.diff(expr,*derivatives) if derivatives else expr,SHAPE)
        for tag,expr in [("H",H),("C",C)]
        for order,i,j,derivatives in (
            [(0,0,0,())]+[(1,i,0,(x,)) for i,x in enumerate(ROW)]
            +[(2,i,j,(x,y)) for i,x in enumerate(ROW) for j,y in enumerate(ROW[i:],i)]
        )
    }
    return {key:[sorted(poly.items()) for poly in recenter_ratio(model,reference)]
            for key,model in models.items()}


def directional_derivative(poly, direction):
    result={}
    for powers,coefficient in poly.items():
        for axis,weight in enumerate(direction):
            power=powers[axis]
            if power and weight:
                key=powers[:axis]+(power-1,)+powers[axis+1:]
                result[key]=result.get(key,Q(0))+coefficient*weight*power
    return {powers:coefficient for powers,coefficient in result.items() if coefficient}


def cleared_hessian(H,C,reference,row_efficiency,bias_slope,bias_tilt=Q(0),anisotropy=Q(0),
                    anisotropy_penalty=Q(1),weighted_anisotropy=False):
    h,c = sp.cancel(U*V*H),sp.cancel(U*V*C)
    if row_efficiency:
        denominator=1+U*U+V*V
        potential_numerator=1-sp.Rational(2,3)*denominator
        # Separate imbalance from the joint off-magnitude and bias direction.
        directions=sp.Matrix([[1,1,0],[-1,1,0],[0,sp.Rational(4,3),1]])
    else:
        ud,vd=1+4*U*U,1+4*V*V
        denominator=ud*vd
        potential_numerator=(ud-2)*vd+(vd-2)*ud
        directions=sp.eye(3)
    if bias_slope is not None:
        directions=sp.Matrix([[1,1,0],[-1,1,0],[0,sp.Rational(bias_slope),1]])
    # Clear the potential denominator, squaring it for the anisotropy correction.
    if weighted_anisotropy:
        extra=denominator**3
        anisotropy_term=sp.Rational(anisotropy_penalty)*denominator**2*(U+V-1)**2-sp.Rational(9,4)*(U-V)**2
    else:
        extra=denominator if anisotropy else 1
        anisotropy_term=(2*U-1)*(2*V-1)-sp.Rational(1-anisotropy_penalty)*(U+V-1)**2
    third=extra*denominator*c*c+sp.sympify(anisotropy)*U*V*h*anisotropy_term
    forms=(extra*denominator*U*V*h,extra*potential_numerator*U*V*h,third)
    polynomials=[recenter(to_poly(form,SHAPE),reference) for form in forms]
    if bias_tilt:
        polynomials=[tilt_centered_poly(poly,bias_tilt) for poly in polynomials]
        for j in range(3):
            directions[2,j]-=sp.Rational(bias_tilt)*(directions[0,j]+directions[1,j])
    vectors=[tuple(Q(c) for c in directions.col(j)) for j in range(3)]
    return {(i,j):[sorted(directional_derivative(directional_derivative(poly,vectors[i]),vectors[j]).items())
                    for poly in polynomials]
            for i in range(3) for j in range(i,3)}


def check_weighted_projector_bound():
    # By symmetry sort the absolute coordinates and use their consecutive gaps.
    a,b,c=sp.symbols("a b c")
    x,y,z=a,a+b,a+b+c
    h=x*x+y*y+z*z
    cyclic=((x,y,z),(y,z,x),(z,x,y))
    spread=sum((v-w)**2 for _,v,w in cyclic)
    imbalance=sum(u*u*(v*v+w*w)**2*(v-w)**2 for u,v,w in cyclic)
    assert all(t>=0 for t in sp.Poly(4*h**3*spread-27*imbalance,a,b,c).coeffs())


def model_at_bias(models,bias):
    return next(iter(models.values())) if len(models)==1 else models[bias>Q(1,2)]


def center_beta(qc,stationary,limits):
    lo,hi=limits
    def value(bias):
        return exact_polynomial(model_at_bias(stationary,bias),(bias,qc))
    if not value(lo)>0>value(hi):
        raise Uncertified("equalized root outside selected hinge chamber")
    for _ in range(82):
        m=(lo+hi)/2
        if value(m)>0:lo=m
        else:hi=m
    return Interval(lo,hi)


def nodeset(x):return [float(x.lo),float(x.hi)]


def local_boxes(beta,upper_hinge,cross_hinge,polynomial_local,bias_tilt,extend_own_hinge=False,
                row_efficiency=False,tilted_box=None):
    """Choose a convex box on which the selected local polynomial applies."""
    half=Q(1,2)
    if extend_own_hinge:
        margin=half-beta.hi
        radius=min(Q(3,250),margin/4)
        padding=min(3*beta.lo/4,margin/4)
        ratio=(half-radius,half+radius)
        return [(ratio,ratio,(Q(0),beta.hi+padding))]
    if bias_tilt:
        if tilted_box:
            radius,width=tilted_box
        elif cross_hinge:
            radius,width=Q(3,250),Q(3,500)
        elif upper_hinge:
            radius,width=(Q(1,125),Q(1,250)) if row_efficiency else (Q(9,500),Q(3,250))
        else:
            margin=half-beta.hi
            radius=min(Q(3,250),3*margin/5)
            width=min(Q(1,200),margin/5)
        ratio=(half-radius,half+radius)
        return [(ratio,ratio,(beta.lo-width,beta.hi+width))]
    if cross_hinge:
        radius=Q(".006") if row_efficiency else Q(".0175")
        ratio=(half-radius,half+radius)
        return [(ratio,ratio,(beta.lo-radius,beta.hi+radius))]
    if polynomial_local:
        margin=min(beta.lo-half,1-beta.hi) if upper_hinge else min(beta.lo,half-beta.hi)
        cap=Q(".018") if upper_hinge else Q(".023")
        radius=min(cap,margin/5)
        if radius<=0:
            raise Uncertified("local box crosses a hinge boundary")
        ratio=(half-radius,half+radius)
        return [(ratio,ratio,(beta.lo-radius,beta.hi+radius))]

    templates=(
        ((".45",".55"),(".45",".55"),(".12",".21")),
        ((".47",".505"),(".47",".505"),(".012",".027")),
        ((".489",".512"),(".489",".512"),(".466",".488")),
    )
    for template in templates:
        box=tuple(tuple(map(Q,axis)) for axis in template)
        if box[2][0]<beta.lo<beta.hi<box[2][1]:
            return [box]

    left=min(Q(".07"),(half-beta.hi)/2)
    right=min(Q(".07"),beta.lo/3)
    down=min(Q(".05"),(beta.lo-2*right)/2)
    up=min(Q(".05"),(half-left-beta.hi)/2)
    if min(left,right,down,up)<=0:
        raise Uncertified("local box crosses a hinge boundary")
    return [
        ((half-left,half+right),(half-left,half+right),(beta.lo-down,beta.hi+up)),
    ]


def moving_reference(qi,stationary,models,limits,reference_subdivisions=1):
    qc=(qi.lo+qi.hi)/2
    rad=(qi.hi-qi.lo)/2
    betac=center_beta(qc,stationary,limits)
    bc=(betac.lo+betac.hi)/2
    shifted={side:{name:recenter_ratio(model,(bc,qc)) for name,model in branch.items()}
             for side,branch in models.items()}
    rootpolys={side:recenter(poly,(bc,qc)) for side,poly in stationary.items()}
    def root_test(b0):
        return Evaluation((Interval.point(b0-bc),qi-qc)).poly(model_at_bias(rootpolys,b0))
    bi=betac
    if rad:
        bw=rad*min(Q(1),4*qc)
        while True:
            blo,bhi=betac.lo-bw,betac.hi+bw
            if not limits[0]<blo<bhi<limits[1]:raise Uncertified("activation slab crosses hinge")
            if root_test(blo).lo>0>root_test(bhi).hi:break
            bw*=2
        bi=Interval(blo,bhi)
    def evaluate_bias(bias,activation,keys):
        values={name:[] for name in keys}
        for side,branch in shifted.items():
            lo,hi=(Q(1,2),Q(1)) if side else (Q(0),Q(1,2))
            lo,hi=max(lo,bias.lo),min(hi,bias.hi)
            if lo<=hi:
                ev=Evaluation((Interval(lo,hi)-bc,activation-qc))
                for name in keys:
                    values[name].append(ev.ratio(branch[name]))
        return {name:Interval(min(iv.lo for iv in intervals),max(iv.hi for iv in intervals))
                for name,intervals in values.items()}
    quantities=evaluate_bias(bi,qi,next(iter(shifted.values())))
    try:
        beta_derivative=-quantities["sq"]/quantities["sb"]
    except AssertionError as error:
        raise Uncertified("root curvature unresolved") from error
    A_der=quantities["Aq"]
    K_der=quantities["Kq"]+quantities["Kb"]*beta_derivative
    if reference_subdivisions>1:
        A_parts=[]
        K_parts=[]
        step=(qi.hi-qi.lo)/reference_subdivisions
        for i in range(reference_subdivisions):
            activation=Interval(qi.lo+step*i,qi.lo+step*(i+1))
            bias=betac+beta_derivative*(activation-qc)
            bias=Interval(max(bias.lo,bi.lo),min(bias.hi,bi.hi))
            part=evaluate_bias(bias,activation,("Aq","Kq","Kb","sq","sb"))
            slope=-part["sq"]/part["sb"]
            A_parts.append(part["Aq"])
            K_parts.append(part["Kq"]+part["Kb"]*slope)
        A_der=Interval(min(part.lo for part in A_parts),max(part.hi for part in A_parts))
        K_der=Interval(min(part.lo for part in K_parts),max(part.hi for part in K_parts))
    center=evaluate_bias(betac,Interval.point(qc),("A","K"))
    return bi,center["A"],center["K"],A_der,K_der


def verify_tied_ratio_cap(qlo,variance_floor,loss_ceiling,ratio):
    """Use the two conditional own-row losses when a_j >= ratio虏 a_i."""
    ratio_squared=ratio**2
    active_floor=qlo/3
    if min(active_floor*((ratio_squared-1)/(ratio_squared+1))**2,
           variance_floor*(1-1/ratio_squared)**2)<=loss_ceiling:
        raise Uncertified("tied length exteriors do not exclude the ratio cap")
    pending=[(Q(1),ratio_squared)]
    while pending:
        lo,hi=pending.pop()
        lower=variance_floor*(1-hi/ratio_squared)**2+active_floor*((lo-1)/(lo+1))**2
        if lower>loss_ceiling:
            continue
        if hi-lo<Q(1,2**16):
            raise Uncertified("tied length quartic does not exclude the ratio cap")
        midpoint=(lo+hi)/2
        pending.extend(((lo,midpoint),(midpoint,hi)))


def rank_deficit_donor_caps(tiers,tangent_floor,four_line_donor):
    """Bound both ratios of a donor whenever the rank deficit is too small to pay."""
    efficiency_caps=[1/(1+ratio**2) for ratio,_ in tiers]
    max_slack=max(slack for _,slack in tiers)
    if tangent_floor*(1-2*efficiency_caps[0])<=2*max_slack:
        raise Uncertified("rank deficit may not pay for two large rows")
    donor_caps=[]
    for efficiency_cap,(_,slack) in zip(efficiency_caps,tiers):
        deficit_limit=slack/tangent_floor
        donor_floor=1-efficiency_cap/2-3*deficit_limit/2
        if donor_floor<=0:
            raise Uncertified("positive donor efficiency floor")
        ratio_squared=(1-donor_floor)/donor_floor
        if four_line_donor:
            cutoff=tiers[0][0]
            short_limit=1/(2*cutoff**2)
            opposite_limit=Q(1,5)
            quartet_deficit=(opposite_limit-short_limit)**2/(
                (1+2*short_limit)*(1+opposite_limit)*(2+opposite_limit+short_limit))
            if (short_limit>=opposite_limit or tangent_floor*quartet_deficit<=slack
                    or tangent_floor*(Q(1,2)-2*efficiency_cap)<=2*slack):
                raise Uncertified("four-line rank-deficit budget")
            ratio_squared=max(ratio_squared,opposite_limit/2)
        squared_cap=ceil(1024**2*ratio_squared)
        root=isqrt(squared_cap)
        donor_caps.append(Q(root+(root**2<squared_cap),1024))
    return donor_caps


def efficiency_deficit_domains(tiers,tangent_floor):
    max_slack=max(slack for _,slack in tiers)
    if tangent_floor*(2-3*tiers[0][0])<=3*max_slack:
        raise Uncertified("rank deficit may not pay for three low-efficiency rows")
    return [[float(cutoff),float(slack),float(1-cutoff/2-3*slack/(2*tangent_floor))]
            for cutoff,slack in tiers]


def efficiency_pair_donors(tiers,tangent_floor):
    donors=[]
    for i,(cutoff,slack) in enumerate(tiers):
        for other_cutoff,other_slack in tiers[i:]:
            budget=slack+other_slack
            floor=2-cutoff-other_cutoff-budget/tangent_floor
            if floor<1:
                donors.append([float(floor),float(budget)])
    return donors


def four_line_efficiency_limits(tiers,tangent_floor):
    largest=tiers[0][0]
    slack=max(allowance for _,allowance in tiers)
    if (tangent_floor*(Q(1,2)-2*largest)<=2*slack or
            tangent_floor*(Q(3,2)-3*largest)<=3*slack):
        raise Uncertified("insufficient four-line deficit for multiple low-efficiency rows")
    limits=[]
    for cutoff,allowance in tiers:
        cap=cutoff/(1-cutoff)
        deficit=(1-cap)**2/(2*(cap+1)*(cap+3))
        if tangent_floor*deficit<=allowance:
            raise Uncertified("four-line donor with opposite length above the longer neighbor")
        limits.append([float(cap),float(allowance)])
    return limits


def asymmetric_donor_domains(tiers,spreads,tangent_floor,bins,adaptive=False,projected_rotation=False):
    denominator=2**22

    def root(value,upper=False):
        scaled=max(Q(0),value)*denominator**2
        integer=isqrt(scaled.numerator//scaled.denominator)
        if upper and integer**2<scaled:
            integer+=1
        return Q(integer,denominator)

    full=[]
    half=[]
    for (cutoff,slack),spread in zip(tiers,spreads):
        tilted=isinstance(spread,list)
        for index in range(bins):
            width=spread[index] if tilted else spread
            deficit=slack*Q(index+1,bins)/tangent_floor
            remaining=slack*Q(bins-index,bins)
            center=1-(cutoff+deficit)/2
            floor,ceiling=center-width,center+width
            if ceiling<=1:
                full.append([float(ceiling),float(remaining)])
            if tilted:
                lower_end=max(floor,tiers[0][0],1-cutoff-deficit)
                upper_end=min(Q(1),ceiling)
                resolution=160
            else:
                if floor<=0 or ceiling>1:
                    raise Uncertified("asymmetric donor probability range")
                lower_end,upper_end=floor,ceiling
                resolution=100
            if lower_end>=upper_end:
                continue
            if adaptive:
                slope=remaining/(2*width) if tilted else None
                intercept=float(slope*floor) if tilted else None
                domain=[float(lower_end),float(upper_end),float(remaining/2),0,
                        float(slope) if tilted else None,intercept,float(cutoff),float(deficit)]
                if projected_rotation:
                    assert tilted
                    domain.extend([float(slack/(bins*tangent_floor)),bins-index])
                half.append(domain)
                continue
            pieces=max(1,ceil((upper_end-lower_end)*resolution))
            for part in range(pieces):
                lower=lower_end+(upper_end-lower_end)*Q(part,pieces)
                upper=lower_end+(upper_end-lower_end)*Q(part+1,pieces)
                contrast=max(Q(0),root(1-cutoff-deficit)-root(upper+cutoff+deficit-1,True))
                minimum=max(Q(0),root(1-upper-deficit)*contrast/(upper+deficit)-root(2*deficit,True)/lower)
                if tilted:
                    slope=remaining/(2*width)
                    half.append([float(lower),float(upper),float(slope*(upper-floor)),float(minimum),
                                 float(slope),float(slope*floor)])
                else:
                    half.append([float(lower),float(upper),float(remaining/2),float(minimum)])
    return {"full":full,"half":half}


def verify_slab(qlo,qhi,stationary,models,limits,local_data,upper_hinge,cross_hinge,
                polynomial_local,row_efficiency,nonnegative_offset,bias_tilt,extend_own_hinge=False,
                efficiency_balance=None,efficiency_tiers=None,tied_ratio_cap=None,paired_tier_donors=False,
                rank_deficit_donors=False,four_line_donor=False,efficiency_deficit_tiers=None,
                rank_deficit_donor_disks=False,tilted_box=None,anisotropy=Q(0),anisotropy_penalty=Q(1),
                activation_polynomial=False,anisotropy_slope=Q(0),anisotropy_origin=Q(0),
                weighted_anisotropy=False,split_donor_spreads=None,four_line_efficiency_donors=False,
                integrated_local=None,merge_efficiency_donors=False,weighted_bridge=None,
                asymmetric_donor_bins=0,reference_subdivisions=1,adaptive_donor_contrast=False,
                weighted_deficit_multiplier=None,projected_donor_rotation=False):
    qc=(qlo+qhi)/2
    qi=Interval(qlo,qhi)
    bi,Ac,Kc,A_der,K_der=moving_reference(qi,stationary,models,limits,reference_subdivisions)
    A=Ac+A_der*(qi-qc)
    tangent=Kc+K_der*(qi-qc)
    anisotropy_range=anisotropy+anisotropy_slope*(qi-anisotropy_origin)
    if row_efficiency:
        if tangent.lo<=0:raise Uncertified("row-efficiency tangent sign")
        if weighted_deficit_multiplier is not None:
            assert weighted_anisotropy and weighted_bridge is not None and weighted_deficit_multiplier>0
            deficit_charge=weighted_deficit_multiplier*anisotropy_range.hi
        else:
            projector_factor=Q(1,3) if weighted_anisotropy else Q(1,2)
            perturbation_factor=Q(101,18) if weighted_anisotropy else Q(7,2)
            deficit_charge=perturbation_factor*anisotropy_penalty*anisotropy_range.hi/(anisotropy_penalty-projector_factor)
        if deficit_charge>=tangent.lo:
            raise Uncertified("anisotropy allowance exceeds the rank-deficit slope")
    elif tangent.hi>=0:
        raise Uncertified("reciprocal tangent sign")
    Ubound=(qc-3*Ac+(1-3*A_der)*(qi-qc)).hi
    var=Interval.point(qc/3-qc*qc/4)+(Q(1,3)-qi/2)*(qi-qc)
    if Ubound>=var.lo:raise Uncertified("compact length lower bound")
    amin,amax=Q(1,2),Q(2)
    while (1-amin)**2*var.lo<=Ubound:amin*=Q(4,5)
    while qlo/3*((amax-1)/(amax+1))**2<=Ubound:amax*=Q(5,4)
    max_ratio=Q(1)
    inverse_cap_squared=1 if row_efficiency else 4
    while inverse_cap_squared*max_ratio**2<=amax/amin:max_ratio*=Q(5,4)
    if tied_ratio_cap is not None and tied_ratio_cap<max_ratio:
        verify_tied_ratio_cap(qlo,var.lo,Ubound,tied_ratio_cap)
        max_ratio=tied_ratio_cap
    min_ratio=Q(0) if row_efficiency else 1/(4*max_ratio)
    if not row_efficiency:
        # On the event that the own input and the stronger partner are both
        # uniform, the smaller-coefficient dense row bound excludes large ratios.
        for cutoff in (Q(2),Q(9,4),Q(5,2),Q(3)):
            if cutoff>=max_ratio:
                break
            dense_loss=cutoff**2/(12*(1+cutoff**2))
            margin=Ac+2*Kc-qc/3+dense_loss*qc**2
            derivative=A_der+2*K_der-Q(1,3)+2*dense_loss*qi
            if (margin+derivative*(qi-qc)).lo>0:
                max_ratio=cutoff
                break

    translated,reference,scaled_local=local_data
    if integrated_local is not None:
        fixture=[]
    elif scaled_local:
        ratio,offset,slope,deficit=scaled_local
        scaled_slope=tangent/qi**2
        if scaled_slope.lo<slope.lo or scaled_slope.hi>slope.hi or bi.hi>=qi.lo*offset.hi:
            raise Uncertified("moving reference outside the scaled Hessian bounds")
        if deficit.lo:
            scaled_loss=(qc/3-Ac+(Q(1,3)-A_der)*(qi-qc))/qi**2
            if scaled_loss.lo<deficit.lo:
                raise Uncertified("reference loss outside the scaled Hessian bounds")
        bounds=(ratio.lo,ratio.hi)
        fixture=[(bounds,bounds,(Q(0),qi.lo*offset.hi))]
    else:
        fixture=local_boxes(bi,upper_hinge,cross_hinge,polynomial_local,bias_tilt,extend_own_hinge,
                            row_efficiency,tilted_box)
    for (ul,uh),(vl,vh),(bl,bh) in fixture:
        assert ul<Q(1,2)<uh and vl<Q(1,2)<vh
        assert bl<bi.lo<=bi.hi<bh
        if bias_tilt:
            # Check the affine hinge differences in tilted coordinates.
            u_delta=(ul-Q(1,2),uh-Q(1,2))
            v_delta=(vl-Q(1,2),vh-Q(1,2))
            u_hinge=[(bias_tilt-1)*u+bias_tilt*v for u,v in product(u_delta,v_delta)]
            v_hinge=[bias_tilt*u+(bias_tilt-1)*v for u,v in product(u_delta,v_delta)]
            if upper_hinge:
                assert bl-Q(1,2)+min(u_hinge)>0 and bl-Q(1,2)+min(v_hinge)>0
            elif not cross_hinge:
                assert bh-Q(1,2)+max(u_hinge)<0 and bh-Q(1,2)+max(v_hinge)<0
            assert bl+bias_tilt*(u_delta[0]+v_delta[0])>0
            shifts=[(bias_tilt-1)*(u+v) for u,v in product(u_delta,v_delta)]
            assert bl+min(shifts)>0 and bh+max(shifts)<1
            continue
        if not extend_own_hinge:
            assert 1-uh-vh+bl>0
        if cross_hinge:
            assert 0<bl and bh<ul+vl
        elif upper_hinge:
            assert max(uh,vh)<bl and bh<ul+vl
        elif extend_own_hinge:
            assert 0<=bl and bh<min(ul,vl)
        else:
            assert 0<bl and bh<min(ul,vl)
        if extend_own_hinge:
            def potential(t):
                return (4*t*t-1)/(4*t*t+1)
            # The reciprocal potential is increasing at these positive ratios.
            potential_sum=Interval(potential(ul)+potential(vl),potential(uh)+potential(vh))
            if (A+tangent*potential_sum).lo<=0:
                raise Uncertified("own-hinge extension requires a positive row tangent")
    node_fixture={
        "activationRange":nodeset(qi),"target":nodeset(A),"tangent":nodeset(tangent),
        "targetCenter":nodeset(Ac),"tangentCenter":nodeset(Kc),
        "targetDerivative":nodeset(A_der),"tangentDerivative":nodeset(K_der),
        "activationCenterBracket":nodeset(Interval.point(qc)),
        "ratios":[float(min_ratio),float(max_ratio)],
        "localBoxes":[[list(map(float,span)) for span in box] for box in fixture],
        "localReference":list(map(float,reference)),
        "polynomialLocal":polynomial_local,
        "scaledLocal":bool(scaled_local),
        "crossHinge":cross_hinge,
        "extendOwnHinge":extend_own_hinge,
        "rowEfficiency":row_efficiency,
        "anisotropy":float(anisotropy),
        "anisotropyRange":nodeset(anisotropy_range) if anisotropy_slope else None,
        "anisotropyCenter":float(anisotropy+anisotropy_slope*(qc-anisotropy_origin)),
        "anisotropySlope":float(anisotropy_slope),
        "anisotropyPenalty":float(anisotropy_penalty),
        "weightedAnisotropy":weighted_anisotropy,
        "efficiencyBalance":list(map(float,efficiency_balance)) if efficiency_balance else None,
        "efficiencyTiers":[list(map(float,tier)) for tier in efficiency_tiers] if efficiency_tiers else None,
        "pairedTierDonors":paired_tier_donors,
        "rankDeficitDonors":list(map(float,rank_deficit_donor_caps(efficiency_tiers,tangent.lo,four_line_donor)))
            if rank_deficit_donors else None,
        "efficiencyDeficitDomains":efficiency_deficit_domains(efficiency_deficit_tiers,tangent.lo)
            if efficiency_deficit_tiers else None,
        "efficiencyPairDonors":efficiency_pair_donors(efficiency_deficit_tiers,tangent.lo)
            if efficiency_deficit_tiers else None,
        "fourLineEfficiencyDonors":four_line_efficiency_limits(efficiency_deficit_tiers,tangent.lo)
            if four_line_efficiency_donors else None,
        "rankDeficitDonorDisks":rank_deficit_donor_disks,
        "activationPolynomial":activation_polynomial,
        "asymmetricDonors":asymmetric_donor_domains(efficiency_deficit_tiers,split_donor_spreads,
                                                     tangent.lo,asymmetric_donor_bins,adaptive_donor_contrast,
                                                     projected_donor_rotation)
            if asymmetric_donor_bins else None,
        "mergeEfficiencyDonors":merge_efficiency_donors,
        "efficiencySplitDonors":None if asymmetric_donor_bins else [
            [float(1-cutoff/2-slack/(2*tangent.lo)-spread),
             float(1-cutoff/2-slack/(2*tangent.lo)+spread)]
            for (cutoff,slack),spread in zip(efficiency_deficit_tiers,split_donor_spreads)
        ] if split_donor_spreads else None,
        "nonnegativeOffset":nonnegative_offset,
        "weightedBridge":weighted_bridge.fixture(qlo,qhi) if weighted_bridge else None,
        "integratedLocal":({"box":integrated_local,"betaBracket":nodeset(bi)}
                           if integrated_local is not None else None),
        "localBiasTilt":float(bias_tilt),
        "localModel":{":".join(map(str,key)):[[[*powers,float(c)] for powers,c in poly] for poly in model]
                      for key,model in translated.items()},
    }
    path=Path(__file__).with_name("verify_equilateral_tangent_slab.cjs")
    with tempfile.TemporaryDirectory(prefix="mais-first-cap-") as scratch:
        data_path=Path(scratch)/"fixture.json"
        data_path.write_text(json.dumps(node_fixture),encoding="utf8")
        run=subprocess.run(["node",str(path),str(data_path)],capture_output=True,text=True)
    if run.returncode:
        detail=next(
            (line for line in run.stderr.splitlines() if line.startswith(
                ("Error:","AssertionError","TypeError","RangeError","ReferenceError"))),
            "global row cover failed",
        )
        raise Uncertified(detail)
    print("certified",qlo,qhi,run.stdout.strip().replace("\n"," | "),flush=True)


def activation_slabs(lo,hi,width,breaks=(),end=None):
    """Subdivide the initial grid while retaining its original reference interval."""
    if any(not lo<point<hi for point in breaks):
        raise ValueError("each --slab-break must be inside the activation interval")
    n=ceil((hi-lo)/width)
    step=(hi-lo)/n
    end=hi if end is None else end
    prefix=(end-lo)/step
    if not lo<end<=hi or (prefix.denominator!=1 and end not in breaks):
        raise ValueError("--prefix-end must be an interior or final grid endpoint")
    grid=sorted({lo+i*step for i in range(int(prefix)+1)}.union(point for point in breaks if point<=end))
    return list(zip(grid,grid[1:]))


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("lo",type=Q)
    parser.add_argument("hi",type=Q)
    parser.add_argument("--width",type=Q,default=Q(1,512))
    parser.add_argument("--jobs",type=int,default=1)
    parser.add_argument("--prefix-end",type=Q)
    parser.add_argument("--slab-break",type=Q,action="append",default=[],
                        help="add a breakpoint to the initial activation grid")
    chambers=parser.add_mutually_exclusive_group()
    chambers.add_argument("--upper-hinge",action="store_true")
    chambers.add_argument("--cross-hinge",action="store_true")
    chambers.add_argument("--extend-own-hinge",action="store_true",
                          help="use the lower-hinge polynomial bound beyond the own-input endpoint")
    parser.add_argument("--polynomial-local",action="store_true")
    parser.add_argument("--row-efficiency",action="store_true")
    parser.add_argument("--anisotropy-compensation",type=Q,default=Q(0),
                        help="use an aggregate correction for unequal off ratios at LO")
    parser.add_argument("--anisotropy-slope",type=Q,default=Q(0),
                        help="change the aggregate correction linearly with activation")
    parser.add_argument("--anisotropy-penalty",type=Q,default=Q(1),
                        help="penalize joint changes in both ratios in the aggregate correction")
    parser.add_argument("--weighted-anisotropy",action="store_true",
                        help="weight the imbalance by the square of the relative efficiency")
    parser.add_argument("--integrated-weighted-local",action="store_true",
                        help="certify the fixed weighted anchor or bridge with an integrated Hessian")
    parser.add_argument("--balance-efficiency",nargs=2,type=Q,metavar=("RATIO","SLACK"),
                        help="compensate the slack of large-ratio rows using a distinct small-ratio row")
    parser.add_argument("--efficiency-tier",action="append",nargs=2,type=Q,metavar=("RATIO","SLACK"),
                        help="use a tighter tied donor rectangle for each increasing large-ratio threshold")
    parser.add_argument("--tied-ratio-cap",type=Q,help="certify an upper ratio from two tied own-row losses")
    parser.add_argument("--paired-tier-donors",action="store_true",help="use the two actual ratio tiers for the largest donor")
    parser.add_argument("--rank-deficit-donors",action="store_true",
                        help="charge large rows against the rank deficit and a high-efficiency donor")
    parser.add_argument("--four-line-donor",action="store_true",
                        help="also check the four-line cap donor on a single ratio tier")
    parser.add_argument("--efficiency-deficit-tier",action="append",nargs=2,type=Q,
                        metavar=("EFFICIENCY","SLACK"),help="allocate slack below decreasing efficiency thresholds")
    parser.add_argument("--rank-deficit-donor-disks",action="store_true",
                        help="use the three-row donor efficiency disk instead of its containing square")
    parser.add_argument("--efficiency-split-donor",action="append",type=Q,metavar="SPREAD",
                        help="use two half-slack donors or one full-slack donor for the corresponding efficiency tier")
    parser.add_argument("--four-line-efficiency-donors",action="store_true",
                        help="check the longer neighbor's deficit-adjusted bound at the four-line cap")
    parser.add_argument("--merge-efficiency-donors",action="store_true",
                        help="merge nested donor requirements and bound each efficiency domain radially")
    parser.add_argument("--reference-subdivisions",type=int,default=1,
                        help="subdivide the stationary activation-derivative enclosure")
    parser.add_argument("--adaptive-donor-contrast",action="store_true",
                        help="bound the donor contrast on each adaptive row box")
    parser.add_argument("--projected-donor-rotation",action="store_true",
                        help="use the exact near-projector row rotation to tighten tilted donor credits")
    parser.add_argument("--asymmetric-donor-widths",type=Q,nargs="+",action="append",default=[],
                        help="one positive tilted donor width per deficit bin, repeated per tier")
    parser.add_argument("--asymmetric-donor-bins",type=int,default=0,
                        help="split rank deficit into bins and use near-projector asymmetric donors")
    parser.add_argument("--activation-polynomial",action="store_true",
                        help="preserve centered activation cancellations in the exterior and local Hessian")
    parser.add_argument("--nonnegative-offset",action="store_true")
    parser.add_argument("--local-bias-slope",type=Q)
    parser.add_argument("--tilted-local",action="store_true")
    parser.add_argument("--tilted-local-box",nargs=2,type=Q,metavar=("RATIO_RADIUS","BIAS_HALF_WIDTH"),
                        help="set the local box dimensions in the tilted coordinates")
    parser.add_argument("--scaled-local",action="store_true",
                        help="certify a common local Hessian in scaled offset coordinates")
    parser.add_argument("--scaled-radius",type=Q,default=Q(1,20),
                        help="ratio radius around 1/2 in the scaled Hessian box")
    args=parser.parse_args()
    if not 0<args.lo<args.hi<=1 or args.width<=0 or args.jobs<1:
        parser.error("require 0<lo<hi<=1, positive width, and at least one worker")
    upper,cross=args.upper_hinge,args.cross_hinge
    if args.tilted_local and (args.extend_own_hinge or not args.local_bias_slope or args.local_bias_slope<=0):
        parser.error("--tilted-local requires a positive --local-bias-slope and excludes --extend-own-hinge")
    if args.tilted_local_box and (not args.tilted_local or min(args.tilted_local_box)<=0):
        parser.error("--tilted-local-box requires --tilted-local and positive dimensions")
    bias_tilt=args.local_bias_slope/2 if args.tilted_local else Q(0)
    row_efficiency=args.row_efficiency
    anisotropy=args.anisotropy_compensation
    anisotropy_slope=args.anisotropy_slope
    anisotropy_penalty=args.anisotropy_penalty
    anisotropy_end=anisotropy+anisotropy_slope*(args.hi-args.lo)
    use_anisotropy=bool(anisotropy or anisotropy_slope)
    if min(anisotropy,anisotropy_end)<0 or (use_anisotropy and (not row_efficiency or args.balance_efficiency
            or args.efficiency_tier or args.efficiency_deficit_tier)):
        parser.error("anisotropy compensation must be nonnegative and requires row efficiency without another slack rule")
    minimum_penalty=Q(1,3) if args.weighted_anisotropy else Q(1,2)
    if not minimum_penalty<anisotropy_penalty<=1 or ((args.weighted_anisotropy or anisotropy_penalty!=1)
                                                   and not use_anisotropy):
        parser.error(f"the selected anisotropy correction requires a penalty in ({minimum_penalty}, 1]")
    if args.weighted_anisotropy:
        check_weighted_projector_bound()
    anisotropy_model=sp.Rational(anisotropy)+sp.Rational(anisotropy_slope)*(q-sp.Rational(args.lo))
    if args.balance_efficiency:
        cutoff,slack=args.balance_efficiency
        if not row_efficiency or cutoff<=1 or slack<=0:
            parser.error("--balance-efficiency requires --row-efficiency, RATIO > 1 and SLACK > 0")
    if args.efficiency_tier:
        if not row_efficiency or args.balance_efficiency:
            parser.error("--efficiency-tier requires --row-efficiency and excludes --balance-efficiency")
        cutoffs,slacks=zip(*args.efficiency_tier)
        if cutoffs[0]<=1 or any(a>=b for a,b in zip(cutoffs,cutoffs[1:])) or min(slacks)<=0:
            parser.error("tier ratios must strictly increase from above one and slacks must be positive")
    if args.tied_ratio_cap is not None and (args.tied_ratio_cap<=1 or not row_efficiency):
        parser.error("--tied-ratio-cap requires --row-efficiency and a ratio above one")
    if args.paired_tier_donors and not args.efficiency_tier:
        parser.error("--paired-tier-donors requires --efficiency-tier")
    if args.rank_deficit_donors and (not args.efficiency_tier or args.paired_tier_donors):
        parser.error("--rank-deficit-donors requires --efficiency-tier and excludes --paired-tier-donors")
    if args.four_line_donor and (not args.rank_deficit_donors or len(args.efficiency_tier)!=1):
        parser.error("--four-line-donor requires --rank-deficit-donors and a single --efficiency-tier")
    if args.efficiency_deficit_tier:
        if not row_efficiency or args.efficiency_tier or args.balance_efficiency:
            parser.error("--efficiency-deficit-tier requires --row-efficiency and excludes ratio tiers")
        cutoffs,slacks=zip(*args.efficiency_deficit_tier)
        if not 0<cutoffs[-1]<=cutoffs[0]<Q(2,3) or min(slacks)<=0 or any(
                a<=b for a,b in zip(cutoffs,cutoffs[1:])):
            parser.error("efficiency thresholds must strictly decrease below 2/3 and slacks must be positive")
    if args.efficiency_split_donor and (not args.efficiency_deficit_tier or
            len(args.efficiency_split_donor)!=len(args.efficiency_deficit_tier) or
            min(args.efficiency_split_donor)<0):
        parser.error("use one nonnegative split-donor spread per efficiency-deficit tier")
    if args.reference_subdivisions<1:
        parser.error("the reference subdivision count must be positive")
    if args.adaptive_donor_contrast and not args.asymmetric_donor_bins:
        parser.error("adaptive donor contrast requires asymmetric donor bins")
    if args.projected_donor_rotation and (not args.adaptive_donor_contrast or not args.asymmetric_donor_widths):
        parser.error("projected donor rotation requires adaptive donor contrast and tilted donor widths")
    if args.asymmetric_donor_bins and (args.asymmetric_donor_bins<0 or not args.merge_efficiency_donors
                                       or not (args.asymmetric_donor_widths or args.efficiency_split_donor)):
        parser.error("asymmetric donor bins require merged donors and donor widths")
    if args.asymmetric_donor_widths and args.efficiency_split_donor:
        parser.error("use either tilted asymmetric donor widths or fixed split-donor widths")
    if args.asymmetric_donor_widths and (not args.efficiency_deficit_tier or not args.asymmetric_donor_bins
            or len(args.asymmetric_donor_widths)!=len(args.efficiency_deficit_tier)
            or any(len(tile)!=args.asymmetric_donor_bins or min(tile)<=0 for tile in args.asymmetric_donor_widths)):
        parser.error("provide one positive asymmetric donor width per deficit tier and bin")
    if args.merge_efficiency_donors and (not args.efficiency_deficit_tier or args.four_line_efficiency_donors):
        parser.error("--merge-efficiency-donors requires three-row efficiency-deficit tiers")
    if args.four_line_efficiency_donors and not args.efficiency_deficit_tier:
        parser.error("--four-line-efficiency-donors requires --efficiency-deficit-tier")
    if args.rank_deficit_donor_disks and (not args.rank_deficit_donors or args.four_line_donor):
        parser.error("--rank-deficit-donor-disks requires three-row rank-deficit donors")
    if args.extend_own_hinge and row_efficiency:
        parser.error("--extend-own-hinge uses the reciprocal potential")
    if args.scaled_local and not args.extend_own_hinge:
        parser.error("--scaled-local requires --extend-own-hinge")
    if args.scaled_local and not 0<args.scaled_radius<Q(1,2):
        parser.error("--scaled-radius must lie in (0,1/2)")
    polynomials=(upper or cross or args.polynomial_local or args.extend_own_hinge or
                 row_efficiency or args.local_bias_slope is not None)
    limits=(Q(1,2),Q(1)) if upper else (Q(0),Q(1,2))
    if cross:
        limits=(Q(0),Q(1))
    sides=(False,True) if cross else (upper,)
    symmetric_moments={side:row_moments(side,side) for side in sides}
    integrated_local=weighted_bridge=None
    if args.integrated_weighted_local:
        from verify_weighted_integrated_local import (
            ACTIVATION, BRIDGE_ACTIVATION, BRIDGE_SLOPE, COMPENSATION, MEAN_PENALTY,
            bridge_weight, verify_weighted_bridge, verify_weighted_integrated_local,
        )

        allowed=(args.weighted_anisotropy and anisotropy_penalty==MEAN_PENALTY
                 and not (upper or cross or args.extend_own_hinge))
        anchor=(allowed and anisotropy==COMPENSATION and anisotropy_slope==0
                and ACTIVATION[0]<=args.lo<args.hi<=ACTIVATION[1])
        bridge=(allowed and anisotropy==bridge_weight(args.lo)
                and anisotropy_slope==BRIDGE_SLOPE
                and BRIDGE_ACTIVATION[0]<=args.lo<args.hi<=BRIDGE_ACTIVATION[1]
                and args.activation_polynomial
                and not (args.balance_efficiency or args.efficiency_tier
                         or args.efficiency_deficit_tier))
        if anchor:
            integrated_local=verify_weighted_integrated_local(*symmetric_moments[False],SHAPE)
            print("weighted integrated Hessian certified",flush=True)
        elif bridge:
            weighted_bridge=verify_weighted_bridge(*symmetric_moments[False],SHAPE)
            integrated_local=[[float(a),float(b)] for a,b in weighted_bridge.shape_box]
            print("weighted bridge root, affine bound, local Hessian and bias clamp certified",flush=True)
        else:
            parser.error("--integrated-weighted-local requires the fixed weighted anchor or bridge schedule")

    stationary,models={},{}
    for side,(H,C) in symmetric_moments.items():
        stationary[side],models[side]=center_models(H,C,row_efficiency)
    qref=(args.lo+args.hi)/2
    betac=center_beta(qref,stationary,limits)
    bmid=(betac.lo+betac.hi)/2
    reference=(Q(1,2),Q(1,2),bmid,qref)
    scaled_local=None
    if integrated_local is not None:
        translated={}
    elif args.scaled_local:
        from verify_scaled_equilateral_hessian import check_hessian, scaled_row_moments

        H,C=symmetric_moments[False]
        unit_trial=(q-6*C+3*H).subs({U:sp.Rational(1,2),V:sp.Rational(1,2),B:0})
        assert sp.cancel(unit_trial-q*q*(3+q)/8)==0
        _,_,h1,c1=scaled_row_moments(H,C)
        ratio=Interval(Q(1,2)-args.scaled_radius,Q(1,2)+args.scaled_radius)
        offset=Interval(Q(0),Q(1,10))
        refined=args.lo>=Q(1,20)
        slope=Interval(Q(-23,200),Q(-19,200)) if refined else Interval(Q(-1,8),Q(-1,12))
        deficit=Interval(Q(1,10) if refined else Q(0),(3+args.hi)/24)
        assert args.hi*offset.hi<ratio.lo
        checked=check_hessian(h1,c1,Interval(args.lo,args.hi),ratio,offset,deficit,slope,
                              bisect_activation=refined)
        print("scaled reciprocal Hessian boxes",checked,flush=True)
        scaled_local=(ratio,offset,slope,deficit)
        translated={}
    elif cross:
        translated={(int(a),int(b),*key):value
                    for a,b in product((False,True),repeat=2)
                    for key,value in cleared_hessian(
                        *row_moments(a,b),reference,row_efficiency,args.local_bias_slope,bias_tilt,
                        anisotropy_model,anisotropy_penalty,args.weighted_anisotropy).items()}
    elif polynomials:
        translated=cleared_hessian(*symmetric_moments[upper],reference,row_efficiency,
                                  args.local_bias_slope,bias_tilt,anisotropy_model,anisotropy_penalty,
                                  args.weighted_anisotropy)
    else:
        translated=moment_derivatives(*symmetric_moments[upper],reference)
    end=args.prefix_end if args.prefix_end is not None else args.hi
    try:
        original=activation_slabs(args.lo,args.hi,args.width,args.slab_break,end)
    except ValueError as error:
        parser.error(str(error))
    assert original[0][0]==args.lo and original[-1][1]==end
    assert all(a[1]==b[0] for a,b in zip(original,original[1:]))
    local_data=(translated,reference,scaled_local)

    def certify(original_slab):
        pending=[original_slab]
        count=0
        while pending:
            lo,hi=pending.pop()
            try:
                verify_slab(lo,hi,stationary,models,limits,local_data,upper,cross,polynomials,
                            row_efficiency,args.nonnegative_offset,bias_tilt,args.extend_own_hinge,
                            args.balance_efficiency,args.efficiency_tier,args.tied_ratio_cap,args.paired_tier_donors,
                            args.rank_deficit_donors,args.four_line_donor,args.efficiency_deficit_tier,
                            args.rank_deficit_donor_disks,args.tilted_local_box,anisotropy,anisotropy_penalty,
                            args.activation_polynomial,anisotropy_slope,args.lo,args.weighted_anisotropy,
                            args.asymmetric_donor_widths or args.efficiency_split_donor,args.four_line_efficiency_donors,
                            integrated_local=integrated_local,merge_efficiency_donors=args.merge_efficiency_donors,
                            weighted_bridge=weighted_bridge,asymmetric_donor_bins=args.asymmetric_donor_bins,
                            reference_subdivisions=args.reference_subdivisions,
                            adaptive_donor_contrast=args.adaptive_donor_contrast,
                            projected_donor_rotation=args.projected_donor_rotation)
            except Uncertified as error:
                if hi-lo<=Q(1,2**20):raise
                midpoint=(lo+hi)/2
                print("splitting",lo,hi,str(error).splitlines()[-1],flush=True)
                pending.extend(((midpoint,hi),(lo,midpoint)))
            else:
                count+=1
        return count

    with ThreadPoolExecutor(max_workers=args.jobs) as workers:
        count=sum(workers.map(certify,original))
    print("complete slab cover",args.lo,end,"slabs",count,flush=True)


if __name__=="__main__":
    main()
