# Exact linear evolution at a shrinking cylindrical cut

Fix the previously used incoming Dirichlet-mode Fock representation of the polarized cap, with radial clock b(t)=R−t and ℏ=8G=1. Take a fixed 0<T<R and a real weight f with f/√b absolutely continuous on [0,T]. The exact cutoff propagators for the **linear part** of the paired charge have a strong endpoint limit after scalar rephasing if and only if

    I(T) = ∫₀ᵀ f(t)/√(R−t) dt = 0.

The statement also applies to the identical linear part of the on-shell action rate. The full operators have quadratic terms that act nontrivially even on a vacuum.

## Driven oscillators

The positive zeros zⱼ of J₀ label the incoming modes, ωⱼ=zⱼ/R. In the common Fock embedding, a cutoff generator acts as the identity evolution on the omitted modes. Put

    Hlin,N(t) = f(t) Σⱼ≤N [cⱼ(t) aⱼ† + conjugate(cⱼ(t)) aⱼ] + λN(t) 1,
    cⱼ(t) = −exp(iωⱼt) J₀(ωⱼb(t))/(R√ωⱼ |J₁(zⱼ)|).

Here λN is any real integrable scalar. These finite fields are essentially self-adjoint on the finite-particle domain. On the exponential-vector domain their Schrödinger evolution equals exp(iθN)W(αN), where W(α)=exp(a†(α)−a(α)) and αⱼ=−i∫₀ᵀ f cⱼ. One way to see the ordering exactly is to approximate the drive by steps. Each step gives a displacement; the Weyl product adds their parameters and multiplies by exp(i Im Σⱼ αlater,ⱼ conjugate(αearlier,ⱼ)). At fixed N the integrable drive yields the integrated displacement and a convergent double integral for that scalar phase; λN contributes −∫λN to θN. The resulting Weyl operator acts on the entire Fock space. [Construction and strong continuity on exponential vectors, §2.2](https://arxiv.org/html/1703.00404#S2.SS2) · [Normalized cap modes](https://github.com/FransDevelopment/open-math-agents/blob/eccaaed07ad344634c8a9699fcf352ab9a2fe11e/research/effective/PositiveCut.md)

For fixed T the rim stays a positive distance from the axis. The Hankel expansion is uniform there. One exponential in the cosine has phase ωⱼ(t+b)−π/4=zⱼ−π/4. The other oscillates at 2ωⱼ, and integration by parts costs O(ωⱼ⁻¹) under the stated assumption. The resulting endpoint displacement satisfies

    αⱼ = i exp(i(zⱼ−π/4)) I(T)/(2√zⱼ) + O_{R,T,f}(j⁻³ᐟ²),
    |αⱼ|² = |I(T)|²/(4πj) + O_{R,T,f}(j⁻²).

The error estimates use zⱼ=π(j−1/4)+O(j⁻¹). This extends the preceding half-radius calculation to every fixed T<R. Constants may depend on R−T. [Smeared mode derivation](https://github.com/FransDevelopment/open-math-agents/blob/eccaaed07ad344634c8a9699fcf352ab9a2fe11e/research/effective/SmearedCut.md) · [Hankel expansion](https://dlmf.nist.gov/10.17.E3) · [Positive-zero expansion](https://dlmf.nist.gov/10.21.E19)

For nonzero I, let sN=Σⱼ≤N |αⱼ|². The vacuum images are coherent vectors with overlap modulus exp[−(sM−sN)/2] for M≥N. For any N one can take M large enough that sM−sN≥2. Whatever phases multiply the vectors, their squared distance is at least 2(1−exp(−1))>1. Thus no cutoff phases can give a strong endpoint limit. If I=0, the displacement lies in ℓ² since |αⱼ|=O(j⁻³ᐟ²). Removing θN gives W(αN)→W(α) strongly on every Fock vector, by strong continuity. Determining convergence without rephasing additionally requires control of θN modulo 2π. [Weyl product and continuity](https://arxiv.org/html/1703.00404#S2.SS2)

## Endpoint versus path

The criterion at an intermediate time s replaces I(T) by I(s). Demanding a strong limit modulo phases at **every** endpoint forces I(s)=0 for every s, hence f=0 almost everywhere by the fundamental theorem for absolutely continuous primitives. For example f(t)=√b(t)(t/T−1/2) has I(T)=0 and I(T/2)=−T/8. This drive has a valid endpoint displacement at T and fails the vacuum Cauchy test at T/2.

## Omitted-state norm in equation (4.31)

The paper bounds the error in a glued amplitude by a sum of omitted-state norms at its intermediate cuts. Fix the incoming vacuum and choose ΠM to retain **every occupation of the first M radial modes**, with every higher mode in its vacuum. This is an infinite-rank projection that tends strongly to the identity as M increases. Under the Fock factorization by these two mode sets, the N-cutoff coherent state with N≥M is a product, and its probability to find the omitted modes in their joint vacuum is exp[−(sN−sM)]. Therefore the precise squared norm discarded in this term of (4.31) is

    ‖(1−ΠM) UN Ω‖² = 1−exp[−(sN−sM)].

The term on the right of (4.31) uses the square root of this expression. If I(T)≠0, for every fixed M taking N→∞ sends the squared discarded norm to **one**. Taking M→∞ afterwards leaves one. At fixed N it vanishes identically once M≥N, giving zero in the opposite order. If I(T)=0, then sN increases to a finite S and for all N≥M the discarded probability is at most S−sM. Hence it tends to **zero uniformly** in the dynamics cutoff as M→∞. A direct four-mode product-state projection keeping two radial modes gave 0.2782458907 for both the measured and predicted discarded probability. The test distinguishes cutoff-uniform convergence for this family from the strong convergence of ΠM applied to a single fixed Fock vector. An error bound with a large right side does not imply that an individual amplitude error is large. [Paper, equation (4.31)](https://arxiv.org/html/2611.34924v1#S4.E31)

## Extra linear terms and the complete generator

Additional linear contributions must be expressed in the same canonical variables, clock and normalization before their complex displacements can be added. If the second drive gives exp(i(zⱼ−π/4)) B/√zⱼ plus an ℓ² remainder, the combined sequence is in ℓ² precisely when B=−iI(T)/2. This follows by linearity of ℓ² and divergence of Σ1/zⱼ. Equal moduli with a different phase do not suffice. A stationary amplitude in an independent orthogonal one-particle sector also cannot cancel the original. This condition tests purely additive linear drives. A quadratic generator can rotate or squeeze the modes, changing the drive even in an interaction-picture reduction.

Equation (3.53b) prescribes H∘ι−Θ(∂ₜι)+∂ₜχ at fixed canonical coordinates. Equation (3.52) determines δχ from the pullback of the symplectic potential. Appendix B.3 requires embedding variations before imposing gauges and imposes matching at intermediate cuts. These equations prescribe how to calculate the remaining coefficient once the pullback and matching are supplied. They do not give the additional coefficient B in these incoming cylindrical oscillator coordinates. Assigning it by a boundary phase choice alone would omit the accompanying shifts of Θ and H. The continuum evolution of the full generator and the assumptions of (4.31) therefore remain open in this example. [Equations (3.52)–(3.55)](https://arxiv.org/html/2611.34924v1#S3.E52) · [Cap and joint contributions](https://arxiv.org/html/2611.34924v1#A2.SS3)

## Checks and formal boundary

Lean proves equivalence of zero leading modulus and summability of the squared coefficients under the scaled-amplitude error bound; it also proves the metric non-Cauchy conclusion under the phase-independent coherent-overlap bound and a squared-norm estimate for adding remainders. The Fock representation, Weyl action, Bessel estimates and the identification of this generator's linear part are analytic inputs. [Lean proofs](WeylCap.lean)

Direct integration at T=0.63R gave a squared-displacement shell slope of 0.0293448 from modes 257–512 for f=1, versus the predicted 0.0293652. The balanced profile gave 2.87×10⁻⁹ at T and 1.7825×10⁻⁴ at T/2, versus zero and 1.7838×10⁻⁴. Adding a separately integrated linear drive with opposite stationary amplitude left shell energy 1.99×10⁻⁹. Finally, a 28-level direct Schrödinger solve with a real scalar counterterm reproduced the predicted coherent vector up to phase with norm error 1.05×10⁻¹². [Numerical check](check_weyl.py)
