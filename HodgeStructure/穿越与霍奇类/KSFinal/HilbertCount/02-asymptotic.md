# 若行列式缺失，点数方向上的半数偏差有严格正首项

沿用[两个整级数](./01-signed.md)。存在正实常数 $K_+,K_-$，使
$$
\begin{aligned}
 [q^n]H&\sim K_+\, n^{-447/4}\exp(4\pi\sqrt n),\\
 [q^n]D&\sim K_-\, n^{-203/2}\exp(\sqrt{15}\pi\sqrt n).
\end{aligned}
\tag{4}
$$
第二行是带符号级数的**逐项**结论，不只是实轴上的增长。特别地，若行列式未代数实现，则
$$
           \frac{a_n}{h_n}-\frac12
              \sim \frac{K_-}{2K_+}\, n^{41/4}
                    \exp\big(-(4-\sqrt{15})\pi\sqrt n\big).
\tag{5}
$$
若行列式已代数，比例恒等于一。这里不假定前一种情形确实存在。

## 一　主项与常数

写 $q=e^{-t+i\phi}$，$\rho=e^{-t}$，$w=t-i\phi$。按两种符号依次设
$$
\begin{array}{c|ccccc}
    & A & c & b & e & \lambda=b+e\\ \hline
 + &4\pi^2 &(2\pi)^{-12}& 12&210&222\\
 - &15\pi^2/4 &(2\pi)^{-11}\pi^{-1/2}&23/2&190&403/2
\end{array}
$$

当 $t\to0^+$ 且 $\phi=t^{3/2}x$、$x$ 固定时，由 [Dedekind eta 变换](https://dlmf.nist.gov/27.14) 有
$$
                  B_\varepsilon(q)\sim c\,w^b\exp(A/w).
$$
这是把 $F(e^{-w})\sim (w/(2\pi))^{1/2}\exp(\pi^2/(6w))$ 代入，因 $\Re(1/w)\to\infty$，遗漏的变换后乘积趋一。

将每个角度取成 $\theta_j=t u_j$。对固定 $u$，
$$
      J(e^{-t+i t^{3/2}x},tu)\longrightarrow
                 L(u)=\prod_{k\ge1}(1+u^2/k^2)^{-1}.
$$
逐项极限成立，且第 $k$ 份分母相对于分子的额外项为
$2q^k(1-\cos(tu))/(1-q^k)^2$，绝对值至多 $u^2/k^2$，用尾积控制即可。

变换后的 $t^{-e}d\mu_\varepsilon$ 趋向以下密度，$r=10$，
$$
   d\nu_+=\frac{2^{-r}}{r!\pi^r}\prod_j u_j^2\prod_{i<j}(u_i^2-u_j^2)^2\,du,
\qquad
   d\nu_-=\frac{2^r}{r!\pi^r}\prod_{i<j}(u_i^2-u_j^2)^2\,du.
$$
这是因为每个余弦差贡献 $t^2/2$，正号还多 $r$ 份二阶零。两个幂次为 $e_+=2r^2+r,e_-=2r^2-r$。令
$$
           I_\varepsilon=\int_{\mathbb R_+^r}\prod_j L(u_j)\,d\nu_\varepsilon,
                  \qquad K_\varepsilon=
            \frac{c\, I_\varepsilon A^{\lambda/2+1/4}}{2\sqrt\pi}.
$$
这些数严格为正且有限，有限性也可只保留 $L$ 中充分多个因子得到。

## 二　靠近正实轴的统一控制

不能把带符号系数的实轴渐近直接当成系数估计。以下在原特征值乘积中作绝对值估计，始终留出至少两枚固定的一。在负分支先把一枚正一和一枚负一合成 $1/(1-q^{2k})$。余下的每个因子绝对值都至多为把所有相位抹去后的正实值，全部抹去恰为 $B_\varepsilon(\rho)$。

当 $|\phi|\le t$，对每个角度，只用共轭特征值对的前 $M$ 个因子，归一化后有
$$
    \prod_{k=1}^M\frac{(1-\rho^k)^2}
             {|1-q^k e^{i\theta}|\,|1-q^k e^{-i\theta}|}
                       \le C_M (1+(\theta/t)^2)^{-M}.
$$
若 $\theta\le 2Mt$ 用平凡上界一即可。否则 $k|\phi|\le\theta/2$，故 $\pm\theta+k\phi$ 至 $2\pi\mathbb Z$ 的距离至少 $\theta/2$，每个比值用 $O_M(t/\theta)$ 控制。变换后的 $t^{-e}d\mu_\varepsilon$ 由固定多项式控制，取 $M$ 足够大就得到角度方向可积的上界。

留出的一枚固定一贡献
$$
 \log\frac{|F(\rho e^{i\phi})|}{F(\rho)}
  =-\sum_{k,l\ge1}\frac{\rho^{kl}}{l}(1-\cos(kl\phi))
  \le-\sum_{k\ge1}\rho^k(1-\cos(k\phi)).
$$
最后一个正和恰为
$$
       \frac{\rho(1+\rho)(1-\cos\phi)}
         {(1-\rho)((1-\rho)^2+2\rho(1-\cos\phi))}
   \ \gg\ \min(\phi^2/t^3,1/t)\qquad(|\phi|\le\pi).
$$
因此在 $|\phi|\le t$ 内还得到对 $x=\phi/t^{3/2}$ 的高斯上界。在 $t<|\phi|\le\pi$ 内，只用这一枚固定一和其余因子的平凡上界，全部贡献已相对于 $B_\varepsilon(\rho)$ 指数小，任意固定 $t$ 幂的损失都可忽略。尤其负分支在其他单位根没有同级峰。

## 三　逐系数

取 $t=\sqrt{A/n}$，按圆周积分取第 $n$ 个系数。主弧中
$$
                 A/w+nt-i n\phi=2\sqrt{An}-Ax^2+o(1)
$$
对固定 $x$ 成立。由上节的联合支配收敛，将角度积分和系数积分一起取极限。角度给 $I_\varepsilon t^e$，径向主因子给 $ct^b\exp(2\sqrt{An})$，相位积分给
$$
              \frac{t^{3/2}}{2\pi}\int_\mathbb R e^{-Ax^2}dx
                     =\frac{t^{3/2}}{2\sqrt{\pi A}}.
$$
合并为 $K_\varepsilon n^{-\lambda/2-3/4}\exp(2\sqrt{An})$，代入表即得 (4)，并由[条件性解释](./01-signed.md)得 (5)。整个渐近结论依赖前述 Hodge 张量识别，不依赖数值拟合。
