# One radiating Einstein–Rosen cap

The finite-radius reflecting cylinder admits an independently constructed continuum evolution. Two obstructions appear if we try to use it for the finite null-boundary element in Chandrasekaran (4.4). The midpoint Weyl prescription and the spectral prescription already give different transition probabilities in the same reduced coordinates. The fixed reflecting rim also has a different rate of change of the auxiliary energy parameter γ from an inward null rim cut out of the same spacetime. I have no intertwiner identifying the full null-cap GNS evolution with the cavity evolution.

## The cap, clock and classical wave

Take a regular polarized Einstein–Rosen cylinder per unit translational Killing length. Use auxiliary wave time T and radius r. Set ħ=8G=1, where G is the effective gravitational constant per unit length. Use the polarization ψ and metric convention of Gonçalves. At a fixed wall r=R impose ψ(T,R)=0 for all T; clocks on that wall read dτ=exp(γ_R)dT. Fix the empty cylinder's classical energy to zero.

One exact wave is ψ(T,r)=J₀(4r)cos(4T), with R=j₀,₁/4 ≈ 0.601206389. It solves the radial wave equation by Bessel's equation. Axis regularity fixes γ(T,0)=0. The remaining constraints are γ_r=r(ψ_T²+ψ_r²) and γ_T=2rψ_Tψ_r. Hence γ_R is conserved at the reflecting wall even as waves propagate inside. The Brown–York energy there is 2(1−exp(−γ_R)). In these units the auxiliary canonical energy is 2γ_R. Differentiation of the physical energy with respect to the auxiliary energy gives exp(−γ_R), exactly the redshift dT/dτ.

Sources: [Gonçalves, constraints (12–14) and finite-radius energy (51–52)](https://arxiv.org/pdf/gr-qc/0212125) and [Barbero et al., conventions and equations (2.5), (4.2)](https://arxiv.org/pdf/0808.2561). The latter quantizes physical time at spatial infinity. Adapting its spectral prescription to the finite Dirichlet wall is a modeling choice made here.

## A propagator without a radial-mode cutoff

Let ω_j = j₀,ⱼ/R run through the positive Dirichlet Bessel frequencies, indexed from the first zero. On the bosonic Fock occupation basis, the vacuum-normalized auxiliary Hamiltonian has eigenvalue e_n = Σ_j n_j ω_j. The physical spectral Hamiltonian is H_sp = 2(1−exp(−H₀/2)), a bounded self-adjoint operator with norm at most 2. On every square-summable amplitude vector the proper-time propagator multiplies coefficient n by exp[−iτ·2(1−exp(−e_n/2))]. Basis configurations have finite occupation; arbitrary Hilbert states can occupy infinitely many configurations. This is exact within the stated symmetry reduction, boundary conditions and quantization prescription.

The formal calculation constructs the linear isometric equivalence, composition law and small-time error bound on ℓ² over all occupations. For |τ|≤1/2 the error on a vector c is at most 4|τ|‖c‖. The scalar Dyson series sums to the spectral phase for the same autonomous generator. Consequently if one supplies Q(f_t)=−H_sp to the positive-sign exponent in (C.7), it agrees on every occupation coefficient. This comparison does not derive H_sp by quantizing (3.53b).

## An ordering test with a distinct observable

The preprint prescribes midpoint Weyl ordering in the chosen canonical coordinates below (4.4). Apply that rule literally to the *reduced*, unit-mass first oscillator symbol H_sp(q,p)=2[1−exp(−(p²+16q²)/4)]. At ω₁=4 the nonconstant Gaussian part has Weyl kernel
K(u,v)=π^(−1/2) exp[−(u−v)²−(u+v)²]=π^(−1/2) exp(−2u²) exp(−2v²).
This follows by Fourier integration over p with the usual 1/(2π) factor. It is one half of the normalized ground-state projector. The Weyl Hamiltonian therefore gives the same energy 2 to odd oscillator levels one and three. The spectral prescription gives energies differing by Δ=2(exp(−2)−exp(−6))≈0.265713062. The equal superposition of those two levels has return probability zero at τ=π/Δ≈11.8232526 under spectral evolution, and one under the literal Weyl evolution. A common endpoint energy shift cannot change this probability.

At finite higher-mode cutoffs the classical Gaussian factorizes over independent canonical pairs. Its Weyl quantization tensor-factorizes by Fubini on oscillator test functions. The first-mode kernel still annihilates odd states, independently of the spectator modes. One can also take a literal unrenormalized cutoff limit on a common Fock space, extending each cutoff operator by identity on the spectator factors. For frequency ω≥4 the kernel magnitude is π^(−1/2) exp[−(u−v)²−(ω²/16)(u+v)²], dominated by K. The bound |W_ω f|≤K|f| and the rank-one norm ‖K‖=1/2 imply ‖W_ω‖≤1/2. Tensoring N such factors gives ‖W_N‖≤2^(−N). Thus H_N=2(I−W_N) tends in operator norm to 2I and its exponential to a common phase. This is a consequence of this specified regulator and ordering. A different renormalization or quantizing the unreduced theory before imposing the symmetry can change the answer.

## Test on the actual null rim of the same wave

In the (T,r) plane the radial metric is conformal to −dT²+dr². Compare the wall with the ingoing null tube r=R−T for 0≤T<R. On that rim the chain rule and vacuum constraints give dγ/dT=−r(ψ_T−ψ_r)². At T=0 the slope ψ_r=−4J₁(j₀,₁) is nonzero because the zero of J₀ is simple. The fixed-wall derivative is zero and the null-rim derivative is about −2.592537814. Direct quadrature of the constraints and a centered difference give −2.592537808. This is a statement about γ; the null tube does not carry the wall's proper-time clock.

An identification with [the finite null-cap element](https://arxiv.org/html/2611.34924v1#S4.E4) would have to match the boundary radiation and edge degrees of freedom, implement the embedding and endpoint terms in (3.53), and intertwine the same ordered Hamiltonian in a specified state sector. Energy crossing a rim is compatible with unitary evolution of a larger system containing that flux.

The Lean file takes the frequency list and the reduced field constraints as physical inputs. It checks the spectral construction, the Gaussian Fourier identity and odd-state cancellation, the gap and interference, the cutoff limit given its norm bound, and the flux calculation. The separation of Bessel modes, identification of Brown–York time, tensor-product construction of the Weyl cutoff and its identification with the classical symbol are analytic inputs to the formal results.
