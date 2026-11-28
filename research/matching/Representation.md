# Dependence on the chosen Gaussian representation

For the shrinking cylinder's isolated linear drive, changing the incoming Gaussian widths can restore a continuum displacement. If the same representation must also implement a specified free rotation on the original disk, the two requirements are incompatible for a nonzero weighted drive. The second result uses the Weyl relations and applies beyond Gaussian states.

## What the paper specifies

At fixed corner area (4.7) chooses a countable set of incoming canonical pairs and supplies a product Gaussian with chosen centers and positive widths. An excitation of these pairs can mix radiative and corner fluctuations. Section 4.2 chooses one pure extension to the full algebra, giving the GNS inner product (4.16). It does not prescribe an exterior state or the map from these pairs to the radial Dirichlet oscillators of this cylinder. Spatial gluing requires the induced metric, both normal fundamental forms and the normal connection to match under the angular identification and relative boost, and removes simultaneous frame changes. Temporal gluing instead identifies the data on a whole intermediate spacelike cap. [Incoming Gaussian (4.7)](https://arxiv.org/html/2611.34924v1#S4.E7) · [State extension (4.16)](https://arxiv.org/html/2611.34924v1#S4.E16) · [Matching (3.62)–(3.66)](https://arxiv.org/html/2611.34924v1#S3.E62) · [Gluing (4.29)](https://arxiv.org/html/2611.34924v1#S4.E29)

For changes of reference action, (C.4)–(C.6) transport the state by the algebra identification. The resulting inner-product isometry extends onto the two corresponding GNS Hilbert spaces. The boundary-frame formula (C.1) includes the edge action and endpoint phase. These statements do not establish that the cutoff operators for our cylinder converge strongly in a preselected, unchanged incoming Gaussian representation. [Appendix C.1](https://arxiv.org/html/2611.34924v1#A3.SS1)

## The same linear drive in two width conventions

Use b(t)=R−t, ωⱼ=zⱼ/R with zⱼ the jth positive zero of J₀, and 0<T<R. Take a real f with f/√b absolutely continuous. In the centered oscillator vacuum the complex displacement of the jth mode is

    αⱼ = −i ∫₀ᵀ f(t)cⱼ(t) dt,
    cⱼ(t) = −exp(iωⱼt) J₀(ωⱼb)/(R√ωⱼ |J₁(zⱼ)|).

The established uniform, fixed-endpoint expansion is αⱼ=i exp(i(zⱼ−π/4))I/(2√zⱼ)+O(j⁻³ᐟ²), I=∫₀ᵀ f/√b. Since zⱼ=π(j−1/4)+O(1/j), this leading displacement is real to the stated order,

    Re αⱼ = (−1)ʲ I/(2√(πj))+O(j⁻³ᐟ²),   Im αⱼ=O(j⁻³ᐟ²).

This phase uses the real radial Bessel modes, momentum operator P=i√(ω/2)(a†−a), and the initial wave-time origin. A mode rotation changes the quadrature in which to squeeze. [Normalized cylinder coefficient and remainder](https://github.com/FransDevelopment/open-math-agents/blob/51ce5e5196dde776351fbc5a4a83ea920ea308cb/research/general/WeylCap.md) · [Zero asymptotics](https://dlmf.nist.gov/10.21.E19)

With ℏ=1 let the position widths be σⱼ=sⱼ/√(2ωⱼ) in those same canonical coordinates. Since α=δQ/(2σ)+iσδP, the new amplitude is α′ⱼ=sⱼ⁻¹ Re αⱼ+i sⱼ Im αⱼ. Taking sⱼ=j^ε for 0<ε<1 bounds |α′ⱼ|² by a constant times j⁻¹⁻²ε+j⁻³⁺²ε. The series converges even for I≠0. The estimates are uniform over ending times up to any fixed T<R because integration by parts uses only the supremum and integrated absolute derivative of f/√b there. The phase-normalized endpoint Weyl operators consequently form a strongly continuous displacement path in this squeezed sector. The squeeze changes the infinite-product sector: each one-mode vacuum overlap is [2sⱼ/(1+sⱼ²)]¹ᐟ², which tends to zero here. This construction exhibits a choice within the diagonal Gaussian ansatz for the auxiliary mode algebra; extending it to all physical matched observables is separate. [Weyl continuity, §2.2](https://arxiv.org/html/1703.00404#S2.SS2)

## A compatibility test independent of Gaussian widths

Assume, additionally, that a single unitary in the same representation implements the free fixed-disk phase rotation through time R/q, for a positive integer q. This is the auxiliary wave rotation with eigenphases exp(izⱼ/q), using one of the two equivalent sign conventions. Its 2qth power implements exp(2izⱼ). Only this algebraic power is used; the physical shrinking cap need only exist up to T<R.

Let A_N be W(α₁,…,α_N,0,…) multiplied by any scalar phase and B_N its conjugate by the rotation's 2qth power. The Weyl exchange relation gives B_N A_N = exp(iθ_N) A_N B_N with

    θ_N = 2 Σⱼ≤N sin(2zⱼ)|αⱼ|² = −k log N + C + o(1),   k=|I|²/(2π).

Indeed, sin(2zⱼ)=−1+O(j⁻²) and |αⱼ|²=|I|²/(4πj)+O(j⁻²); the errors have a convergent sum. Reversing the phase convention changes the overall sign. For I≠0 and M=⌊exp(π/k)N⌋, exp(i(θ_M−θ_N)) tends to −1. Thus the exchange scalar has no limit.

If A_N converged strongly, then B_N and both ordered products would converge strongly, since the factors are uniformly bounded. On a fixed unit vector, the inner product of the two product vectors equals the exchange scalar, since their norms are one. Convergence of both vectors would force the scalar to converge. This contradiction excludes projective strong convergence of these cutoff displacements in **any** nonzero Hilbert-space representation with the stated rotation. Neither continuity of the whole rotation group nor strong convergence of adjoints is needed.

For comparison, among the diagonal Gaussian states the Bogoliubov off-diagonal coefficient at time R/q has modulus |sⱼ²−sⱼ⁻²| |sin(zⱼ/q)|/2. The sine stays bounded away from zero at large j for each fixed q, by the finitely many residue classes of j modulo q and the quarter shift in zⱼ. The bosonic Hilbert–Schmidt condition therefore forces sⱼ→1. This explains which extra demand the width example sacrifices. The auxiliary fixed-disk rotation is an added hypothesis; (4.7), (C.6) and the full matched Hc do not impose it for these incoming modes. [Implementability theorem, Theorem 1.2](https://www.math.ku.dk/bibliotek/arkivet/phd-theses/phd11ptn.pdf)

The Lean file checks extraction of the exchange scalar from converging complex inner-product-space vectors and the squared amplitude after diagonal squeezing. The cap and Bessel asymptotic, Weyl exchange law and asymptotic nonconvergence of the scalar above are analytic inputs to this application. [Lean source](Representation.lean)
