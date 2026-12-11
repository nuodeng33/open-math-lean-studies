# Three-feature equilateral frontier through activation 0.90

The [three-feature frontier](ROW-EFFICIENCY-FRONTIER.md) extends from \(q=0.88\) through \(q=0.90\). In particular, on this interval the equilateral value is globally optimal for every cap \(c\ge1/2\), so \(c^*(3,2,1-q)=1/2\).

The additional verifier mode merges the nested gain-deficit comparisons. On each efficiency band it imposes the largest deficit required by any donor floor at or below that band. Since \(p=1/(1+u^2+v^2)\), a certified positive efficiency floor \(p_0\) also implies \(u^2+v^2\le 1/p_0-1\). The nonaffine bias search needs only \(b<u+v\le\sqrt{2(1/p_0-1)}\), and the affine regression bound covers larger biases. Both restrictions are enclosed outward before the polynomial comparisons.

## Replay

Run the [tangent slab verifier](verify_equilateral_tangent_slab.py) with the endpoints in the last table and these common options.

~~~text
--row-efficiency --upper-hinge --tilted-local --activation-polynomial --nonnegative-offset --tied-ratio-cap 14
~~~

Pass each row of the chosen tier table as:

~~~text
--efficiency-deficit-tier CUTOFF SLACK --efficiency-split-donor SPREAD
~~~

All decimal coefficients and endpoints are exact rationals.

## Tier table A

| Cutoff | Slack | Spread |
| --- | --- | --- |
| .48 | .000045 | .008 |
| .4175 | .000106 | .015 |
| .3675 | .000174 | .018 |
| .325 | .000245 | .022 |
| .285 | .000334 | .025 |
| .2375 | .000448 | .026 |
| .1775 | .000633 | .030 |
| .085 | .000793 | .009 |

## Tier table B

| Cutoff | Slack | Spread |
| --- | --- | --- |
| .505 | .000022 | .006 |
| .4625 | .000049 | .009 |
| .4275 | .000081 | .012 |
| .3975 | .000113 | .015 |
| .3725 | .000145 | .017 |
| .35 | .000176 | .019 |
| .33 | .000205 | .019 |
| .3125 | .000239 | .020 |
| .2925 | .000282 | .023 |
| .2675 | .000330 | .023 |
| .24 | .000394 | .027 |
| .205 | .000492 | .030 |
| .1525 | .000642 | .030 |
| .0725 | .000768 | .011 |

## Tier table C

| Cutoff | Slack | Spread |
| --- | --- | --- |
| .505 | .000026 | .008 |
| .455 | .000060 | .013 |
| .415 | .000098 | .016 |
| .3825 | .000136 | .017 |
| .355 | .000175 | .019 |
| .33 | .000208 | .019 |
| .31 | .000246 | .022 |
| .2875 | .000294 | .023 |
| .26 | .000350 | .025 |
| .2275 | .000432 | .029 |
| .18 | .000567 | .031 |
| .1025 | .000735 | .020 |

## Slab replays

| Endpoint arguments | Tier table | Additional options | Accepted slabs |
| --- | --- | --- | ---: |
| .88 .89 | A | --prefix-end 599/675 --local-bias-slope 9/5 --tilted-local-box 1/50 9/1000 --width 3/8000 --jobs 4 | 22 |
| 599/675 .89 | A | --local-bias-slope 37/20 --tilted-local-box 9/500 7/1000 --width 1/4000 --jobs 4 | 11 |
| .89 .89999 | B | --prefix-end 44759/50000 --local-bias-slope 9/5 --tilted-local-box 2/125 7/1000 --width 3/8000 --jobs 4 | 14 |
| .895 .89999 | B | --prefix-end 314747/350000 --merge-efficiency-donors --local-bias-slope 37/20 --tilted-local-box 1/50 1/125 --width 3/8000 --jobs 4 | 12 |
| 314747/350000 .89999 | B | --merge-efficiency-donors --local-bias-slope 37/20 --tilted-local-box 1/50 1/125 --width 3/8000 --jobs 2 | 2 |
| .89999 .9 | C | --local-bias-slope 9/5 --tilted-local-box 2/125 7/1000 | 1 |

The third replay extends to \(44759/50000=0.89518\), so it overlaps the fourth replay at its lower end. The union of the 62 accepted rational slabs is exactly \([22/25,9/10]\).
