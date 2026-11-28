# Time ordering on a shrinking Einstein–Rosen rim

At the initial cut of the same polarized cylindrical cap, the translated embedding charge has a nonzero two-time commutator even on a single incoming mode. For the undisplaced frequency-four vacuum its signed expectation has initial derivative **320**. For the original displaced wave the derivative is larger. The cut orientation, radial wave clock, fixed Killing length and 8G=ℏ=1 agree with the preceding calculations. The paper identifies the canonical generator as the sum in (3.53b) and uses its time ordering in §4.1. This calculation isolates the geometric charge E=−∫Qξ for the extension ξ=∂T−(r/b)∂r, with b=R−T. [Canonical generator](https://arxiv.org/html/2611.34924v1#S3.E53) · [Embedding contribution](https://arxiv.org/html/2611.34924v1#A2.E19) · [Time ordering](https://arxiv.org/html/2611.34924v1#S4.SS1)

For a Dirichlet mode w(r)=J₀(ωr), choose ωR a positive zero of J₀ and D=2R²J₁(ωR)². In the incoming solution coordinates [Q,P]=i, write L=(∂T−∂r)ψ=αQ+βP on the rim. Its coefficients are

    √D α(t) = −ω w(b) sin(ωt) − w′(b) cos(ωt)
    √D β(t) =    w(b) cos(ωt) − w′(b) sin(ωt)/ω .

At t=0, α₀=−w′(R)/√D and β₀=0. Differentiating both b(t) and the oscillatory phase gives β′(0)=−2w′(R)/√D. Consequently [L₀,Lₜ]=iδ(t) with δ(0)=0 and δ′(0)=2w′(R)²/D=ω²/R². The factor of two includes the motion of the cut. [Mode and charge conventions](https://github.com/FransDevelopment/open-math-agents/blob/79fad1a7197084a91d551c520a1a042d0f5f8e06/research/ShrinkingBoundary.md)

The cylinder constraints give Eₜ=1−2bLₜ−2b²Lₜ². Set Uₜ=1+2bLₜ, so 2Eₜ=3−Uₜ². On the oscillator polynomial domain the central CCR yields

    [E₀,Eₜ]/i = 4Rb δ(t) (U₀Uₜ+UₜU₀)/2 .

The Gaussian and its polynomial multiples are in the domain of all products used here. For a coherent displacement with m=⟨L₀⟩, the initial variance is ω/(4R²). Only the derivative of δ survives at t=0. Thus

    d/dt ⟨[E₀,Eₜ]⟩/i |₀ = 4ω² [(1+2Rm)²+ω] .

Denote this derivative by Γ. At fixed mode cutoff the antisymmetry and smoothness of the two-time expectation give ⟨[Eₛ,Eᵤ]⟩=iΓ(u−s)+O((|s|+|u|)²). For the convention U′=−iEU, the ordered second Dyson term minus the second term of exp(−i∫E) is −½ times the integral of this commutator over 0<u<s<t. Its vacuum matrix element has leading term +iΓt³/12. A uniform error bound |⟨[Eₛ,Eᵤ]⟩/i−Γ(u−s)|≤Ct² on the time triangle gives an absolute error at most Ct⁴/4 in its imaginary coefficient. This comparison concerns the two second-order terms, which are defined on the Gaussian without requiring convergence of the full Dyson series. 

For the original A=1, B=0 wave, m=ωJ₁(ωR). Positivity gives a nonzero commutator for all sufficiently small positive cut times. In instantaneous oscillator variables [Hosc,Q]=−iP, where Hosc=(P²+ω²Q²)/2. E₀ is a position polynomial, so its initial position commutator vanishes. Furthermore the previously derived pair E₀+J′₀=1 has zero commutator with every later charge. This cancellation illustrates why conclusions about ordering depend on which generator terms have been included. The split into instantaneous oscillator coordinates and solution labels is time dependent. The embedding correction and terminal phase in (3.53b) must be evaluated in that same chart before a comparison with its full generator. [Joint convention](https://arxiv.org/html/2611.34924v1#S3.E15)

## Time ordering after the initial joint cancellation

In the same endpoint convention the pair P(t)=E(t)+J′(t)=1−2η(t) has P(0)=1. The null constraint gives h(t)=η′(t)=(1−E(t))/(2b(t)). Set h₀=h(0), h₁=h′(0). Differentiating the scalar radius factor contributes a multiple of 1−E(0) to h₁, which commutes with h₀. Consequently [h₀,h₁]=[E(0),E′(0)]/(4R²). The smooth finite-mode Taylor expansion gives P(s)=1−2s h₀−s² h₁+O(s³) on the Gaussian polynomial domain. Its commutator with P(v) starts with 2uv(v−u)[h₀,h₁]; the scalar constant commutes with the entire remainder. For 0≤v≤u≤t the imaginary commutator expectation is therefore Γuv(v−u)/(2R²)+O(t⁴). Integrating the second-order difference gives

    ⟨ordered second term − ordinary exponential second term⟩ = +iΓt⁵/(120R²) + O(t⁶).

Thus inclusion of the particular joint-rate pair shifts the first time-ordering correction from cubic to quintic in this test. Each expansion holds at fixed finite cutoff; the remainder may depend on that cutoff. Including an endpoint phase in the canonical potential shifts the Hamiltonian as well. This pair is the specific geometric bookkeeping convention described above. Identifying the full Hc requires all three terms of (3.53b).

For N independent Dirichlet modes in their product vacuum, optionally with the same fixed first-mode displacement, the CCR coefficients and connected variances add. The finite-cutoff slope is

    4 (Σⱼ ωⱼ²) [(1+2Rm)²+Σⱼ ωⱼ] .

There is also a fixed-cut continuum obstruction for the embedding term itself. At t=0, U=1+2RL is a single real Gaussian quadrature of the N-mode state, with mean μ=1+2Rm and variance S=Σⱼωⱼ. Its fourth moment is μ⁴+6μ²S+3S². Since E=(3−U²)/2, this gives

    Var(E₀,N) = μ² S + S²/2,
    ‖(E₀,N−c_N)Ω‖² = Var(E₀,N) + (⟨E₀,N⟩−c_N)² .

Consequently every sequence of real scalar counterterms gives unbounded vector norms in the common Fock space with higher modes in their vacuum. In these units S≥4N and the squared norm is at least 8N². The paired charge is exactly P(0)=1 for every cutoff. The obstruction applies to the isolated unsmeared term on this vacuum at the initial cut.

The ordered Bessel zeros give ωⱼ∼πj/R. The slope divided by N⁵ approaches 2π³/(3R³). This asymptotic concerns derivatives taken separately at zero for each finite cutoff. A fixed positive time continuum limit and the representation of the remaining gravitational edge fields are open. [Bessel recurrences](https://dlmf.nist.gov/10.6) · [Positive zero asymptotics](https://dlmf.nist.gov/10.21.E19)

The Lean file addresses the central polynomial commutator, determinant and expectation derivatives, finite-mode normalizations, positivity, the oscillator velocity identity and the finite-sum simplification. Its inputs include the symplectic normalization, Bessel profile and coherent-state variance. The numerical check evaluates charge products as finite oscillator matrices on the displaced vacuum. Degree four suffices, so eight number states capture the matrix element exactly before floating-point evaluation.

The direct matrix evaluations gave 320.000000034 in the centered vacuum and 1038.620023941 for A=1, against analytic values 320 and 1038.620023832. At N=4096 the slope divided by N⁵ was 95.152485827, against the limiting coefficient 95.123450748.
