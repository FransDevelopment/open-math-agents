# Sign and size of the two center slopes

For every $x$ from $1.20$ through $1.21$, the interior slope $-4e^{2\cos x}\sin x$ exceeds $-9$. On the same interval the exterior slope is strictly below $-9.5$. These strict bounds separate the slopes by more than one half in the stated normalization.

For the interior estimate, $\sin(x/2)\ge x/2-(x/2)^3/6\ge0.56$ implies $\cos x=1-2\sin^2(x/2)\le3/8$. The elementary exponential Taylor remainder gives $e^{3/4}<9/4$. Multiplying by $\sin x\le1$ proves the assertion.

For the exterior estimate put $s=x^2(1-t^2)$, $A=J_0(\sqrt{s})$ and $U=2J_1(\sqrt{s})/\sqrt{s}$, continuously extended by $U(0)=1$. Both profiles have normalized alternating coefficients
$$c_0=1,\quad c_{n+1}=c_n\frac{s/4}{(n+1)(n+1+j)},\quad j=0,1.$$
Throughout $0\le s\le3/2$, these coefficients decrease and are bounded by $(3/8)^n$. The two-term lower partial sums and three-term upper partial sum give $A\ge1-s/4$ and $0\le U\le1-s/8+s^2/192$. Consequently $U^2\le1-s/5$, so
$$2A-sU^2\ge H(s)=2-3s/2+s^2/5\ge H(3/2)=1/5.$$
This sign permits a lower bound on the positive exponential to give an upper bound on the negative integrand.

Divide $[0,1]$ into 64 congruent cells. On cell $i$ let $v_i=(121/100)^2(1-(i/64)^2)$. There $s\le v_i$, $H$ is decreasing and $2A\ge2-v_i/2$. If $E(z)=\sum_{k=0}^5 z^k/k!$, the negative of the integrand is bounded below by $H(v_i)E(2-v_i/2)$. The factor $2x$ is at least $12/5$. The resulting exact rational sum
$$\frac{12}{5}\frac1{64}\sum_{i=0}^{63}H(v_i)E(2-v_i/2)$$
is approximately $9.5116471070$. The comparison with $19/2$ uses rational arithmetic in Lean. The integration uses the same cell endpoints as the rational sum.

`Bounds.lean` proves the direct interior estimate and the quadrature inequality from the displayed Taylor bounds. `BesselProfiles.lean` derives those bounds from the normalized series and proves the exterior inequality for the series, including the continuity required to integrate it.
