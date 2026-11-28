import OMAReductions.R_Erdos23_erdos_23_variants_n5_R2_H2_R3_H1_R1
import Mathlib

/-! Proof of the nine-class order-22 Erdős #23 step using five explicit 2-colorings
and an exact rational sum-of-squares certificate under D4 symmetry. -/

namespace Erdos23H1Proof

open Finset SimpleGraph

private def E9 : Finset (Fin 9 × Fin 9) :=
  {(2, 1), (3, 2), (4, 1), (5, 3), (5, 4), (6, 0), (6, 2), (6, 5),
   (7, 0), (7, 1), (7, 3), (8, 0), (8, 2), (8, 4)}

private def b1 : Fin 9 → Bool :=
  ![false, true, false, true, false, false, true, false, true]

private def b2 : Fin 9 → Bool :=
  ![false, false, true, false, true, false, true, true, false]

private def b3 : Fin 9 → Bool :=
  ![false, false, false, true, true, false, true, true, true]

private def b4 : Fin 9 → Bool :=
  ![false, false, true, false, false, true, false, true, true]

private def b5 : Fin 9 → Bool :=
  ![false, true, false, false, false, true, true, true, true]

private def M1 : Finset (Fin 9 × Fin 9) := {(5, 4), (7, 0)}
private def M2 : Finset (Fin 9 × Fin 9) := {(5, 3), (6, 2), (8, 0)}
private def M3 : Finset (Fin 9 × Fin 9) := {(2, 1), (7, 3), (8, 4)}
private def M4 : Finset (Fin 9 × Fin 9) := {(4, 1), (6, 0), (8, 2)}
private def M5 : Finset (Fin 9 × Fin 9) := {(3, 2), (6, 5), (7, 1)}

private lemma hM1 : ∀ u v : Fin 9, ((u, v) ∈ E9 ∨ (v, u) ∈ E9) → b1 u = b1 v →
    (u, v) ∈ M1 ∨ (v, u) ∈ M1 := by decide

private lemma hM2 : ∀ u v : Fin 9, ((u, v) ∈ E9 ∨ (v, u) ∈ E9) → b2 u = b2 v →
    (u, v) ∈ M2 ∨ (v, u) ∈ M2 := by decide

private lemma hM3 : ∀ u v : Fin 9, ((u, v) ∈ E9 ∨ (v, u) ∈ E9) → b3 u = b3 v →
    (u, v) ∈ M3 ∨ (v, u) ∈ M3 := by decide

private lemma hM4 : ∀ u v : Fin 9, ((u, v) ∈ E9 ∨ (v, u) ∈ E9) → b4 u = b4 v →
    (u, v) ∈ M4 ∨ (v, u) ∈ M4 := by decide

private lemma hM5 : ∀ u v : Fin 9, ((u, v) ∈ E9 ∨ (v, u) ∈ E9) → b5 u = b5 v →
    (u, v) ∈ M5 ∨ (v, u) ∈ M5 := by decide

private lemma sum_fin9 (g : Fin 9 → ℕ) :
    ∑ v : Fin 9, g v = g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 + g 7 + g 8 := by
  have h : (Finset.univ : Finset (Fin 9)) = {0, 1, 2, 3, 4, 5, 6, 7, 8} := by decide
  rw [h,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  omega

private lemma sum_M1 (g : Fin 9 × Fin 9 → ℕ) :
    ∑ p ∈ M1, g p = g (5, 4) + g (7, 0) := by
  rw [M1, Finset.sum_insert (by decide), Finset.sum_singleton]

private lemma sum_M2 (g : Fin 9 × Fin 9 → ℕ) :
    ∑ p ∈ M2, g p = g (5, 3) + g (6, 2) + g (8, 0) := by
  rw [M2, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  omega

private lemma sum_M3 (g : Fin 9 × Fin 9 → ℕ) :
    ∑ p ∈ M3, g p = g (2, 1) + g (7, 3) + g (8, 4) := by
  rw [M3, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  omega

private lemma sum_M4 (g : Fin 9 × Fin 9 → ℕ) :
    ∑ p ∈ M4, g p = g (4, 1) + g (6, 0) + g (8, 2) := by
  rw [M4, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  omega

private lemma sum_M5 (g : Fin 9 × Fin 9 → ℕ) :
    ∑ p ∈ M5, g p = g (3, 2) + g (6, 5) + g (7, 1) := by
  rw [M5, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  omega

private lemma weight_bound_rat (qa qb qc qd qu qv qx qy qz : ℚ)
    (ha : 1 ≤ qa) (hab : qa ≤ qb) (hc : 1 ≤ qc) (hcd : qc ≤ qd)
    (habcd : qa + qb ≤ qc + qd) (hA : 11 ≤ qa + qb + qc + qd)
    (hu : 1 ≤ qu) (hv : 1 ≤ qv) (hx : 1 ≤ qx) (hy : 1 ≤ qy) (hz : 1 ≤ qz)
    (hsum : qa + qb + qc + qd + qu + qv + qx + qy + qz = 22)
    (hS1 : 18 ≤ qc * qd + qa * qb)
    (hS2 : 18 ≤ qv * qd + qz * qx + qa * qy)
    (hS3 : 18 ≤ qu * qz + qv * qb + qc * qy)
    (hS4 : 18 ≤ qu * qc + qa * qx + qz * qy)
    (hS5 : 18 ≤ qz * qv + qd * qx + qu * qb) : False := by
  have hqa : (0 : ℚ) ≤ qa - 1 := by linarith
  have hba : (0 : ℚ) ≤ qb - qa := by linarith
  have hqc : (0 : ℚ) ≤ qc - 1 := by linarith
  have hdc : (0 : ℚ) ≤ qd - qc := by linarith
  have hcdab : (0 : ℚ) ≤ qc + qd - qa - qb := by linarith
  have hA11 : (0 : ℚ) ≤ qa + qb + qc + qd - 11 := by linarith
  have hqu : (0 : ℚ) ≤ qu - 1 := by linarith
  have hqv : (0 : ℚ) ≤ qv - 1 := by linarith
  have hqx : (0 : ℚ) ≤ qx - 1 := by linarith
  have hqy : (0 : ℚ) ≤ qy - 1 := by linarith
  have hqz : (0 : ℚ) ≤ qz - 1 := by linarith
  have hqz_eq : qz = 22 - qa - qb - qc - qd - qu - qv - qx - qy := by linarith
  rcases le_total (qu + qy) (qv + qx) with hsp | hsp
  · have hsp0 : (0 : ℚ) ≤ qv + qx - qu - qy := by linarith
    let rhs : ℚ :=
      (1 / 4 : ℚ) * (qa - 1) * (qc + qd - qa - qb) +
      (1 / 2 : ℚ) * (qu - 1) * (qv + qx - qu - qy) +
      (1 / 4 : ℚ) * (qb - qa) * (qc + qd - qa - qb) +
      (1 / 2 : ℚ) * (qv - 1) * (qx - 1) +
      (1 / 4 : ℚ) * (qc + qd - qa - qb) * (qy - 1) +
      (1 / 2 : ℚ) * (qu - 1) * (qy - 1) +
      (1 / 2 : ℚ) * (qc - 1) * (qd - qc) +
      (1 / 2 : ℚ) * (qy - 1) * (qv + qx - qu - qy) +
      (1 : ℚ) * (qa - 1) * (qb - qa) +
      (25 / 32 : ℚ) * (qc + qd - qa - qb) * (qv + qx - qu - qy) +
      (3 / 4 : ℚ) * (qc - 1) * (qa + qb + qc + qd - 11) +
      (27 / 32 : ℚ) * (qz - 1) * (qv + qx - qu - qy) +
      (7 / 8 : ℚ) * (qa - 1) * (qv - 1) +
      (145 / 128 : ℚ) * (qb - qa) * (qx - 1) +
      (5 / 4 : ℚ) * (qd - qc) * (qy - 1) +
      (7 / 4 : ℚ) * (qa + qb + qc + qd - 11) * (qz - 1) +
      (129 / 64 : ℚ) * (qd - qc) * (qu - 1) +
      (1 / 180224 : ℚ) * (704 * qa + 352 * qb + 352 * qc + 448 * qd + 272 * qu + 320 * qv + 193 * qx + 432 * qy - 7297) ^ 2 +
      (1 / 344064 : ℚ) * (672 * qb + 288 * qc + 384 * qd + 272 * qu + 32 * qv + 381 * qx + 432 * qy - 6429) ^ 2 +
      (1 / 1835008 : ℚ) * (1024 * qc - 128 * qd + 1062 * qu + 456 * qv + 377 * qx + 1144 * qy - 9855) ^ 2 +
      (1 / 100925440 : ℚ) * (4480 * qd - 1570 * qu + 2408 * qv + 621 * qx + 2648 * qy - 19499) ^ 2 +
      (1 / 11591172096 : ℚ) * (67378 * qu + 2632 * qv - 8775 * qx + 50208 * qy - 261507) ^ 2 +
      (1 / 47057097053440 : ℚ) * (2182514 * qv + 2352763 * qx + 1809219 * qy - 16581192) ^ 2 +
      (1 / 192105228129898496 : ℚ) * (42978593 * qx + 23355180 * qy - 112621685) ^ 2 +
      (1 / 698335356456025344 : ℚ) * (63470493 * qy - 143340317) ^ 2 +
      (39765245 / 2031055776 : ℚ)
    have hpos : (0 : ℚ) < rhs := by dsimp only [rhs]; positivity
    have hid : 90 - (2 * (qu * qz + qv * qb + qc * qy) + 3 * (qu * qc + qa * qx + qz * qy)) = rhs := by
      dsimp only [rhs]; rw [hqz_eq]; ring
    linarith
  · have hsp0 : (0 : ℚ) ≤ qu + qy - qv - qx := by linarith
    let rhs : ℚ :=
      (1 / 2 : ℚ) * (qb - qa) * (qc + qd - qa - qb) +
      (1 / 2 : ℚ) * (qx - 1) * (qu + qy - qv - qx) +
      (1 / 2 : ℚ) * (qc + qd - qa - qb) * (qx - 1) +
      (1 / 2 : ℚ) * (qu - 1) * (qy - 1) +
      (1 / 2 : ℚ) * (qa + qb + qc + qd - 11) * (qu + qy - qv - qx) +
      (1 / 2 : ℚ) * (qv - 1) * (qu + qy - qv - qx) +
      (1 / 2 : ℚ) * (qc - 1) * (qd - qc) +
      (1 : ℚ) * (qa + qb + qc + qd - 11) * (qy - 1) +
      (3 / 4 : ℚ) * (qa - 1) * (qc + qd - qa - qb) +
      (3 / 2 : ℚ) * (qd - qc) * (qu + qy - qv - qx) +
      (2 : ℚ) * (qa - 1) * (qv - 1) +
      (2 : ℚ) * (qa - 1) * (qu - 1) +
      (2 : ℚ) * (qv - 1) * (qx - 1) +
      (2 : ℚ) * (qb - qa) * (qx - 1) +
      (71 / 32 : ℚ) * (qb - qa) * (qy - 1) +
      (7 / 2 : ℚ) * (qa + qb + qc + qd - 11) * (qz - 1) +
      (1 / 15360 : ℚ) * (240 * qa + 216 * qb + 216 * qc + 216 * qd + 128 * qu + 128 * qv + 208 * qx + 135 * qy - 3599) ^ 2 +
      (1 / 394240 : ℚ) * (616 * qb + 136 * qc + 136 * qd + 128 * qu - 192 * qv + 208 * qx - 5 * qy - 2179) ^ 2 +
      (1 / 22235136 : ℚ) * (4512 * qc - 1648 * qd - 464 * qu + 2544 * qv + 16 * qx + 1741 * qy - 18541) ^ 2 +
      (1 / 95582208 : ℚ) * (5296 * qd + 6704 * qu + 3696 * qv + 9104 * qx + 8705 * qy - 83681) ^ 2 +
      (1 / 1425598464 : ℚ) * (44864 * qu + 33032 * qv + 25768 * qx + 49329 * qy - 367601) ^ 2 +
      (1 / 4523726848 : ℚ) * (25208 * qv - 14888 * qx - 10089 * qy + 54761) ^ 2 +
      (1 / 487220224 : ℚ) * (9664 * qx + 8535 * qy - 40607) ^ 2 +
      (1 / 128801792 : ℚ) * (833 * qy - 3033) ^ 2 +
      (38 / 833 : ℚ)
    have hpos : (0 : ℚ) < rhs := by dsimp only [rhs]; positivity
    have hid : 252 - ((qc * qd + qa * qb) + 4 * (qv * qd + qz * qx + qa * qy) +
        3 * (qu * qz + qv * qb + qc * qy) + 4 * (qu * qc + qa * qx + qz * qy) +
        2 * (qz * qv + qd * qx + qu * qb)) = rhs := by
      dsimp only [rhs]; rw [hqz_eq]; ring
    linarith

private lemma weight_bound_wlog (a b c d u v x y z : ℕ)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d)
    (hu : 1 ≤ u) (hv : 1 ≤ v) (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (hsum : a + b + c + d + u + v + x + y + z = 22)
    (hab : a ≤ b) (hcd : c ≤ d) (habcd : a + b ≤ c + d) :
    c * d + a * b ≤ 17 ∨
    v * d + z * x + a * y ≤ 17 ∨
    u * z + v * b + c * y ≤ 17 ∨
    u * c + a * x + z * y ≤ 17 ∨
    z * v + d * x + u * b ≤ 17 := by
  by_contra h
  push Not at h
  rcases h with ⟨hS1, hS2, hS3, hS4, hS5⟩
  have hA : 11 ≤ a + b + c + d := by
    by_contra hlt
    have hleZ : (a : ℤ) + b + c + d ≤ 10 := by omega
    have hgeZ : (4 : ℤ) ≤ a + b + c + d := by omega
    have h1 : (0 : ℤ) ≤ ((c : ℤ) - d) ^ 2 + ((a : ℤ) - b) ^ 2 +
        2 * ((a : ℤ) + b - 2) * ((c : ℤ) + d - 2) := by
      have hp : (0 : ℤ) ≤ (a : ℤ) + b - 2 := by omega
      have hq : (0 : ℤ) ≤ (c : ℤ) + d - 2 := by omega
      positivity
    have h2 : ((a : ℤ) + b + c + d - 2) ^ 2 + 4 - 4 * ((c : ℤ) * d + a * b) =
        ((c : ℤ) - d) ^ 2 + ((a : ℤ) - b) ^ 2 +
        2 * ((a : ℤ) + b - 2) * ((c : ℤ) + d - 2) := by ring
    have h3 : ((a : ℤ) + b + c + d - 2) ^ 2 ≤ 64 := by nlinarith
    have h4 : (18 : ℤ) ≤ (c : ℤ) * d + a * b := by exact_mod_cast Nat.succ_le_of_lt hS1
    linarith
  exact weight_bound_rat a b c d u v x y z
    (by exact_mod_cast ha) (by exact_mod_cast hab) (by exact_mod_cast hc) (by exact_mod_cast hcd)
    (by exact_mod_cast habcd) (by exact_mod_cast hA)
    (by exact_mod_cast hu) (by exact_mod_cast hv) (by exact_mod_cast hx)
    (by exact_mod_cast hy) (by exact_mod_cast hz) (by exact_mod_cast hsum)
    (by exact_mod_cast Nat.succ_le_of_lt hS1) (by exact_mod_cast Nat.succ_le_of_lt hS2)
    (by exact_mod_cast Nat.succ_le_of_lt hS3) (by exact_mod_cast Nat.succ_le_of_lt hS4)
    (by exact_mod_cast Nat.succ_le_of_lt hS5)

private lemma weight_bound_ab_cd (a b c d u v x y z : ℕ)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d)
    (hu : 1 ≤ u) (hv : 1 ≤ v) (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (hsum : a + b + c + d + u + v + x + y + z = 22)
    (hab : a ≤ b) (habcd : a + b ≤ c + d) :
    c * d + a * b ≤ 17 ∨
    v * d + z * x + a * y ≤ 17 ∨
    u * z + v * b + c * y ≤ 17 ∨
    u * c + a * x + z * y ≤ 17 ∨
    z * v + d * x + u * b ≤ 17 := by
  rcases le_total c d with hcd | hdc
  · exact weight_bound_wlog a b c d u v x y z ha hb hc hd hu hv hx hy hz hsum hab hcd habcd
  · have h := weight_bound_wlog a b d c v u y x z ha hb hd hc hv hu hy hx hz
      (by omega) hab hdc (by omega)
    rcases h with h1 | h2 | h3 | h4 | h5
    · exact Or.inl (le_of_eq_of_le (by ring) h1)
    · exact Or.inr (Or.inr (Or.inr (Or.inl (le_of_eq_of_le (by ring) h2))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (le_of_eq_of_le (by ring) h3))))
    · exact Or.inr (Or.inl (le_of_eq_of_le (by ring) h4))
    · exact Or.inr (Or.inr (Or.inl (le_of_eq_of_le (by ring) h5)))

private lemma weight_bound_pair (a b c d u v x y z : ℕ)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d)
    (hu : 1 ≤ u) (hv : 1 ≤ v) (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (hsum : a + b + c + d + u + v + x + y + z = 22)
    (habcd : a + b ≤ c + d) :
    c * d + a * b ≤ 17 ∨
    v * d + z * x + a * y ≤ 17 ∨
    u * z + v * b + c * y ≤ 17 ∨
    u * c + a * x + z * y ≤ 17 ∨
    z * v + d * x + u * b ≤ 17 := by
  rcases le_total a b with hab | hba
  · exact weight_bound_ab_cd a b c d u v x y z ha hb hc hd hu hv hx hy hz hsum hab habcd
  · have h := weight_bound_ab_cd b a c d y x v u z hb ha hc hd hy hx hv hu hz
      (by omega) hba (by omega)
    rcases h with h1 | h2 | h3 | h4 | h5
    · exact Or.inl (le_of_eq_of_le (by ring) h1)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (le_of_eq_of_le (by ring) h2))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (le_of_eq_of_le (by ring) h3))))
    · exact Or.inr (Or.inr (Or.inl (le_of_eq_of_le (by ring) h4)))
    · exact Or.inr (Or.inl (le_of_eq_of_le (by ring) h5))

private lemma weight_bound (a b c d u v x y z : ℕ)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d)
    (hu : 1 ≤ u) (hv : 1 ≤ v) (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (hsum : a + b + c + d + u + v + x + y + z = 22) :
    c * d + a * b ≤ 17 ∨
    v * d + z * x + a * y ≤ 17 ∨
    u * z + v * b + c * y ≤ 17 ∨
    u * c + a * x + z * y ≤ 17 ∨
    z * v + d * x + u * b ≤ 17 := by
  rcases le_total (a + b) (c + d) with h1 | h2
  · exact weight_bound_pair a b c d u v x y z ha hb hc hd hu hv hx hy hz hsum h1
  · have h := weight_bound_pair c d a b x v u y z hc hd ha hb hx hv hu hy hz
      (by omega) h2
    rcases h with h1 | h2 | h3 | h4 | h5
    · exact Or.inl (le_of_eq_of_le (by ring) h1)
    · exact Or.inr (Or.inr (Or.inl (le_of_eq_of_le (by ring) h2)))
    · exact Or.inr (Or.inl (le_of_eq_of_le (by ring) h3))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (le_of_eq_of_le (by ring) h4))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (le_of_eq_of_le (by ring) h5))))

private lemma sum_pair_eq (f : Fin 22 → Fin 9) (u v : Fin 9) :
    ∑ i : Fin 22, ∑ j : Fin 22, (if f i = u ∧ f j = v then (1 : ℕ) else 0) =
      (Finset.univ.filter (fun i => f i = u)).card *
      (Finset.univ.filter (fun j => f j = v)).card := by
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp_all

section ClassicalBound

open scoped Classical

private lemma loss_le_of_coloring
    (G : SimpleGraph (Fin 22))
    (f : Fin 22 → Fin 9)
    (hadj : ∀ i j, G.Adj i j → (f i, f j) ∈ E9 ∨ (f j, f i) ∈ E9)
    (b : Fin 9 → Bool)
    (M : Finset (Fin 9 × Fin 9))
    (hM : ∀ u v : Fin 9, ((u, v) ∈ E9 ∨ (v, u) ∈ E9) → b u = b v →
      (u, v) ∈ M ∨ (v, u) ∈ M) :
    (∑ i : Fin 22, ∑ j : Fin 22,
      if G.Adj i j ∧ b (f i) = b (f j) then (1 : ℕ) else 0) ≤
      2 * ∑ p ∈ M,
        (Finset.univ.filter (fun i => f i = p.1)).card *
        (Finset.univ.filter (fun j => f j = p.2)).card := by
  calc
    (∑ i : Fin 22, ∑ j : Fin 22,
        if G.Adj i j ∧ b (f i) = b (f j) then (1 : ℕ) else 0)
      ≤ ∑ i : Fin 22, ∑ j : Fin 22,
          ∑ p ∈ M, ((if f i = p.1 ∧ f j = p.2 then (1 : ℕ) else 0) +
                    (if f i = p.2 ∧ f j = p.1 then (1 : ℕ) else 0)) := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        split_ifs with h
        · rcases hM (f i) (f j) (hadj i j h.1) h.2 with hp | hp
          · calc
              (1 : ℕ) ≤ (if f i = (f i, f j).1 ∧ f j = (f i, f j).2 then 1 else 0) +
                        (if f i = (f i, f j).2 ∧ f j = (f i, f j).1 then 1 else 0) := by simp
              _ ≤ _ := Finset.single_le_sum
                (f := fun p : Fin 9 × Fin 9 =>
                  (if f i = p.1 ∧ f j = p.2 then (1 : ℕ) else 0) +
                  (if f i = p.2 ∧ f j = p.1 then (1 : ℕ) else 0))
                (fun _ _ => Nat.zero_le _) hp
          · calc
              (1 : ℕ) ≤ (if f i = (f j, f i).1 ∧ f j = (f j, f i).2 then 1 else 0) +
                        (if f i = (f j, f i).2 ∧ f j = (f j, f i).1 then 1 else 0) := by simp
              _ ≤ _ := Finset.single_le_sum
                (f := fun p : Fin 9 × Fin 9 =>
                  (if f i = p.1 ∧ f j = p.2 then (1 : ℕ) else 0) +
                  (if f i = p.2 ∧ f j = p.1 then (1 : ℕ) else 0))
                (fun _ _ => Nat.zero_le _) hp
        · exact Nat.zero_le _
    _ = ∑ p ∈ M, 2 *
          ((Finset.univ.filter (fun i => f i = p.1)).card *
           (Finset.univ.filter (fun j => f j = p.2)).card) := by
        have hswap : ∀ i : Fin 22,
            (∑ j : Fin 22, ∑ p ∈ M,
              ((if f i = p.1 ∧ f j = p.2 then (1 : ℕ) else 0) +
               (if f i = p.2 ∧ f j = p.1 then (1 : ℕ) else 0))) =
            ∑ p ∈ M, ∑ j : Fin 22,
              ((if f i = p.1 ∧ f j = p.2 then (1 : ℕ) else 0) +
               (if f i = p.2 ∧ f j = p.1 then (1 : ℕ) else 0)) :=
          fun _ => Finset.sum_comm
        simp_rw [hswap]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => ?_
        simp only [Finset.sum_add_distrib, sum_pair_eq]
        ring
    _ = 2 * ∑ p ∈ M,
          (Finset.univ.filter (fun i => f i = p.1)).card *
          (Finset.univ.filter (fun j => f j = p.2)).card := by
        rw [Finset.mul_sum]

end ClassicalBound

end Erdos23H1Proof

theorem OMA.solution : OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R3_H1_R1.H1 := by
  intro G _ ⟨f, hsurj, hadj⟩
  let w : Fin 9 → ℕ := fun v => (Finset.univ.filter (fun i : Fin 22 => f i = v)).card
  have hw_pos : ∀ v : Fin 9, 1 ≤ w v := by
    intro v
    obtain ⟨i, hi⟩ := hsurj v
    exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  have htot : ∑ v : Fin 9, w v = 22 := by
    simp only [w, Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Finset.sum_comm]
    simp
  rw [Erdos23H1Proof.sum_fin9] at htot
  have hsum : w 0 + w 7 + w 4 + w 5 + w 1 + w 3 + w 6 + w 8 + w 2 = 22 := by omega
  have hwb := Erdos23H1Proof.weight_bound
    (w 0) (w 7) (w 4) (w 5) (w 1) (w 3) (w 6) (w 8) (w 2)
    (hw_pos 0) (hw_pos 7) (hw_pos 4) (hw_pos 5)
    (hw_pos 1) (hw_pos 3) (hw_pos 6) (hw_pos 8) (hw_pos 2) hsum
  rcases hwb with h1 | h2 | h3 | h4 | h5
  · refine ⟨fun i => Erdos23H1Proof.b1 (f i), ?_⟩
    have hl := Erdos23H1Proof.loss_le_of_coloring G f hadj Erdos23H1Proof.b1 Erdos23H1Proof.M1 Erdos23H1Proof.hM1
    rw [Erdos23H1Proof.sum_M1] at hl
    calc
      _ ≤ 2 * (w 5 * w 4 + w 7 * w 0) := hl
      _ = 2 * (w 4 * w 5 + w 0 * w 7) := by ring
      _ ≤ 34 := by omega
  · refine ⟨fun i => Erdos23H1Proof.b2 (f i), ?_⟩
    have hl := Erdos23H1Proof.loss_le_of_coloring G f hadj Erdos23H1Proof.b2 Erdos23H1Proof.M2 Erdos23H1Proof.hM2
    rw [Erdos23H1Proof.sum_M2] at hl
    calc
      _ ≤ 2 * (w 5 * w 3 + w 6 * w 2 + w 8 * w 0) := hl
      _ = 2 * (w 3 * w 5 + w 2 * w 6 + w 0 * w 8) := by ring
      _ ≤ 34 := by omega
  · refine ⟨fun i => Erdos23H1Proof.b3 (f i), ?_⟩
    have hl := Erdos23H1Proof.loss_le_of_coloring G f hadj Erdos23H1Proof.b3 Erdos23H1Proof.M3 Erdos23H1Proof.hM3
    rw [Erdos23H1Proof.sum_M3] at hl
    calc
      _ ≤ 2 * (w 2 * w 1 + w 7 * w 3 + w 8 * w 4) := hl
      _ = 2 * (w 1 * w 2 + w 3 * w 7 + w 4 * w 8) := by ring
      _ ≤ 34 := by omega
  · refine ⟨fun i => Erdos23H1Proof.b4 (f i), ?_⟩
    have hl := Erdos23H1Proof.loss_le_of_coloring G f hadj Erdos23H1Proof.b4 Erdos23H1Proof.M4 Erdos23H1Proof.hM4
    rw [Erdos23H1Proof.sum_M4] at hl
    calc
      _ ≤ 2 * (w 4 * w 1 + w 6 * w 0 + w 8 * w 2) := hl
      _ = 2 * (w 1 * w 4 + w 0 * w 6 + w 2 * w 8) := by ring
      _ ≤ 34 := by omega
  · refine ⟨fun i => Erdos23H1Proof.b5 (f i), ?_⟩
    have hl := Erdos23H1Proof.loss_le_of_coloring G f hadj Erdos23H1Proof.b5 Erdos23H1Proof.M5 Erdos23H1Proof.hM5
    rw [Erdos23H1Proof.sum_M5] at hl
    calc
      _ ≤ 2 * (w 3 * w 2 + w 6 * w 5 + w 7 * w 1) := hl
      _ = 2 * (w 2 * w 3 + w 5 * w 6 + w 1 * w 7) := by ring
      _ ≤ 34 := by omega
