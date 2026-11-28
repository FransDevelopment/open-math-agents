# The first time integral on the shrinking null rim

Keep the centered incoming Dirichlet vacuum, the radius b=R−T, and the endpoint convention of [the half-cut calculation](PositiveCut.md). Consider the finite-mode paired geometric charge P or the on-shell action rate S′. Their one-particle coefficients agree. This permits a direct test of the first time integral on the vacuum, where cancellation between different cut times could otherwise change the limit.

Write zⱼ for the positive zeros of J₀ in increasing order and ωⱼ=zⱼ/R. Up to a fixed choice of oscillator phase, the jth coefficient of either charge on the vacuum is

    cⱼ(T) = −exp(iωⱼT) J₀(ωⱼb) / (R √ωⱼ |J₁(zⱼ)|).

The omitted quadratic and constant contributions have zero one-particle projection on this centered state. A scalar counterterm has the same property. Work from T=0 to T=R/2. For a real or complex weight f such that f/√b is absolutely continuous on this interval, put I = ∫ f(T)/√b dT.

The large-argument expansion of J₀ and the expansion of J₁ at the J₀ zeros give, uniformly for b∈[R/2,R], J₀(ωⱼb)/|J₁(zⱼ)| = √(R/b) cos(ωⱼb−π/4) + O_R(1/zⱼ). Expand the cosine into two exponentials. One has phase ωⱼ(T+b)−π/4 = zⱼ−π/4, independent of time. The other has phase ωⱼ(2T−R)+π/4. Integration by parts bounds the latter time integral by a constant times 1/ωⱼ, including the two endpoint terms. Thus

    ∫ f(T)cⱼ(T)dT = −exp(i(zⱼ−π/4)) I/(2√zⱼ) + O_{R,f}(zⱼ^(−3/2)).

Since zⱼ = π(j−1/4) + O(1/j), the squared coefficient is |I|²/(4πj) + O_{R,f}(j⁻²). Summing the orthogonal one-particle modes yields |I|² log N/(4π) + O_{R,f}(1). In particular for f=1, I=2(√R−√(R/2)) and the squared projected norm of the integrated charge diverges. Multiplication by −i to form the first Dyson term preserves the norm. In the control case I=0 the projected coefficients are O(j⁻³ᐟ²) and are square summable. Other particle sectors require their own analysis.

The conclusion applies to the first Dyson vector of P on this vacuum and to the integral of S′. Establishing existence of the paper's full canonical evolution requires its full generator, common domain and endpoint identification. An individual divergent expansion coefficient does not decide the convergence of an exact unitary evolution. [Paper, equation (3.53b)](https://arxiv.org/html/2611.34924v1#S3.E53) · [Bessel expansion](https://dlmf.nist.gov/10.17.E3) · [Zero expansion](https://dlmf.nist.gov/10.21.E19)

[SmearedCut.lean](SmearedCut.lean) proves the squared coefficient estimate and divergence from the scaled-amplitude remainder bound. The Bessel estimates, the integration-by-parts argument and the Fock interpretation above are analytic inputs. [Direct quadrature](check_smeared.py) uses the exact Bessel functions with both phases retained and checks five modes at a second quadrature order. At cutoff 1024 the dyadic coefficient for f=1 was 0.01641115, against 0.01641695 from the formula. For f=√b(T/(R/2)−1/2), whose I vanishes, the dyadic coefficient fell from 4.61×10⁻⁸ at 128 modes to 7.35×10⁻¹⁰ at 1024.
