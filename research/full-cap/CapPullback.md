# The cap action and its first variation on solution labels

The shrinking Einstein–Rosen cap gives an explicit linear term in the variation of its boundary action. In the radial wave clock it is −2 times the integrated variation of the wave on the incoming null rim, relative to its initial value. Keeping the cap and its swept null data gives a Hamilton–Jacobi description on initial solution labels in which the canonical Hamiltonian has no linear term. The description identifies different times by their common solution. Its quantum identification with the paper’s matched spacelike-cap Hilbert spaces is open.

## Reduce the action, then impose the constraints

Use the signs, affine family and normalization of the previous calculation. Write b=R−t, γ=σ+ψ and

    ds²=e^{2σ}(−dt²+dr²)+e^{2ψ}dz²+r²e^{−2ψ}dφ².

Take a unit period in z, φ of period 2π, 8G=1, a regular axis and the initial reference cap at t=0. The ingoing null normal k is normalized by −n·k=1 against the initial unit cap normal n and affinely continued on each metric. Its joint angle is η=σ(0,R)−σ(t,b). The inaffinity is zero along this entire family, and the expansion integral cancels its area endpoints in the chosen prescription. This is a pullback to a specified metric and normal family. A variation holding an independently chosen normal fixed is a different calculation. [Boundary action](https://arxiv.org/html/2611.34924v1#S3.E15) · [Spacelike cap and joint](https://arxiv.org/html/2611.34924v1#A2.E14)

Within this ansatz the Einstein–Hilbert density, with angular integration and normalization accounted for, is exactly

    r e^{2σ} R⁽⁴⁾ = 2r(ψ_t²−ψ_r²) + ∂t(2rσ_t) + ∂r(−2rσ_r+2γ).

For example the two warped fiber exponents ψ and log r−ψ sum to log r. Contracting their gradient terms and the base curvature gives 2r(σ_tt−σ_rr)+2r(ψ_t²−ψ_r²)+2ψ_r, which is the displayed density. Neither γ's constraint nor the wave equation has been used. Integrating the divergence gives 2[C(T)−C(0)] plus the rim integral of 2[b(dσrim/dt)+γrim], where C=∫₀ᵇrσ_t dr. The axis term vanishes by regularity. The two spacelike GHY terms cancel the cap divergence. Since η′=−dσrim/dt and b′=−1, adding the upper joint 2bη leaves precisely

    S(T) = ∫₀ᵀ [ Lwave(s) + 2(γrim(s)−η(s)) ] ds,
    Lwave = 2∫₀ᵇ r(ψ_t²−ψ_r²)dr.

This identity includes the joint once. On a vacuum solution γrim=∫₀ᵇr(ψ_t²+ψ_r²)dr and it reproduces S′=4∫rψ_t² dr−2η. [Einstein–Rosen equations](https://arxiv.org/pdf/gr-qc/0212125) · [Independent on-shell endpoint calculation](https://github.com/FransDevelopment/open-math-agents/blob/0b7ed6393e342f08f0d9182ae9a41d28bcfcb186/research/CutAction.md)

## The boundary one-form

Let δ vary incoming solution labels at fixed coordinate t,r. Put φrim=ψ(t,b), L=dφrim/dt. The spacelike ADM wave potential is Θcap=4∫₀ᵇ rψ_t δψ dr. In the Einstein ADM expression the trace-curvature pieces cancel between δ log hzz=2δψ and δ log hφφ=−2δψ, giving this normalization. The radial metric component has zero canonical momentum in this gauge. Integrating the variation of Lwave by parts on the **moving** domain gives, on solutions,

    δ∫₀ᵀ Lwave ds = Θcap(T)−Θcap(0)+4∫₀ᵀ b L δφrim ds.

The upper limit velocity contributes the ψ_t portion of L. Varying the entire reduced-action identity therefore gives a concrete potential on the space of solutions, formed from the cap and its elapsed side,

    Θhist(T) = Θcap(T) + 4∫₀ᵀ b L δφrim ds + δ∫₀ᵀ 2(γrim−η) ds
             = Θcap(0) + δ S(T).

Here Θhist names precisely this completed boundary potential; it is constructed on histories. Its exterior derivative equals the initial two-form. A scalar endpoint term cannot supply the missing two-form of the bare cap because its second exterior derivative is zero.

At flat space, vary ψ=a u through a regular vacuum family with γ=O(a²). The first two terms of Θhist have zero value there: each contains a background wave derivative. The exact side term supplies

    δS(T)|₀ = −2∫₀ᵀ [u(s,R−s)−u(0,R)]ds.

It has observable dependence on the interior of the null side. Choose u(t,r)=J₀(ωr)sin(ω(T−t)), with ω=z₁/R and z₁ the first positive zero of J₀. Both rim endpoint field values vanish, but the integrand is strictly positive for 0<s<T<R. Indeed J₀ is positive before z₁, and z₁<3<π (the alternating J₀ series at 3 has negative fourth-order-in-x² upper partial sum). This rules out a function of those two endpoint **rim field values** alone. The original GHY cap data include the normal derivative on the entire disk, and their endpoint difference does reproduce this work for the example. [Bessel series](https://dlmf.nist.gov/10.2.E2) · [Positive zeros](https://dlmf.nist.gov/10.21#i)

## Which Hamiltonian vanishes

Choose Darboux coordinates on the initial data with Θcap(0)=pδq, allowing a time-independent exact primitive if the initial convention differs. In the explicitly completed history description, the previous identity is (3.52) with χ=S(T) plus a function of time. Along fixed solution labels, the temporal coefficient of the pulled-back Poincaré–Cartan form is Θ(∂ₜι)−H=S′. Substitution in (3.53b) gives Hc=−S′+∂ₜχ, a scalar. At linear order for initial Dirichlet modes, H−Θ(∂ₜι) contributes +2ψrim and ∂ₜχ contributes −2ψrim. Their sum has zero stationary mode coefficient. A time-only choice changes the phase, and jointly transforming H, Θ and χ under a genuine boundary-functional change preserves this cancellation. [Fixed-label pullback (3.52)–(3.53)](https://arxiv.org/html/2611.34924v1#S3.E52)

This calculation locates the coefficient in a specified classical history description. The paper chooses matched cut data and requires cap and joint variation before imposing gauges. Its Appendix B.3 enforces the constraints on moving an intermediate cut. The above Θhist explicitly includes the swept side; identifying it with a particular instantaneous reduced cap/edge representation requires reconstructing that data and showing the chart change preserves the required canonical structure. Even if the classical change exists, transporting a Fock state through the chart may require a displacement outside ℓ² or a nonimplementable symplectic map. A scalar Hamiltonian in initial labels by itself establishes neither a unitary map to the instantaneous cut representation nor the continuum limit needed to use (4.31). [Embedding and matching in Appendix B.3](https://arxiv.org/html/2611.34924v1#A2.SS3) · [Cut gluing bound](https://arxiv.org/html/2611.34924v1#S4.E31)

There is also an explicit quantum test of the linear endpoint primitive itself. In the same cutoff initial-mode Weyl prescription, χlin=−2∫₀ᵀψrim ds is the integral of the previously studied linear drive with f=1. Thus exp(+iχ̂lin) has the **opposite** displacement to that isolated drive's propagator, up to scalar ordering phase. At each finite cutoff their product is scalar. For every T>0 in this range, I(T)=2(√R−√(R−T))>0, so neither factor separately converges strongly on the initial vacuum for any scalar rephasing. The endpoint cancellation at fixed cutoff therefore survives as a statement about the product; factorwise unitary implementation of this linear boundary-phase prescription in the continuum fails. Quantizing the complete principal function, which also contains quadratic terms, is a different operator problem. [Exact linear Weyl criterion](https://github.com/FransDevelopment/open-math-agents/blob/51ce5e5196dde776351fbc5a4a83ea920ea308cb/research/general/WeylCap.md)

The numerical check contracts the coordinate Christoffel symbols of an off-shell test metric, adds the two caps and joint, and obtains 0.048580375824 by both the four-dimensional and the reduced calculations. For the first-mode trace example with R=1, T=0.56, direct variation of the GHY caps and joint gave −0.1726523110, equal to the history integral. Lean covers the local curvature algebra, joint cancellation, linear variation of the constrained rate, positivity under the first-zero hypotheses and the conditional Hamilton–Jacobi cancellation. The ADM/Einstein and covariant-field identifications above are analytic derivations. [Lean source](CapPullback.lean) · [Independent numerical check](check_pullback.py)
