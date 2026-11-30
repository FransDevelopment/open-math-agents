import OMAStatements.S_mo_336535

/-!
# Proof of mo-336535: Disjoint Common Transversals of Two Families of Sets

Credit: @FransDevelopment

We prove that for any finite families `A : Fin m → Finset E` and `B : Fin n → Finset E`,
a subset `S : Finset E` is a union of `d` common partial transversals of `A` and `B` if and
only if `S` is a common partial transversal of the `d`-fold repeated families
`repeatFamily d A` and `repeatFamily d B`.

The backward direction is proved via a self-contained König's Line Coloring Theorem for
finite bipartite multigraphs using a directed `{α, β}`-Kempe reachability relation.
-/

namespace MO336535Proof

open OMA.S_mo_336535

private lemma isPartialTransversal_iff_subtype {E ι : Type*} [DecidableEq E] [DecidableEq ι]
    (F : ι → Finset E) (S : Finset E) :
    IsPartialTransversal F S ↔
      ∃ φ : S → ι, Function.Injective φ ∧ ∀ e : S, e.1 ∈ F (φ e) := by
  classical
  constructor
  · rintro ⟨I, f, hinj, hmem, himg⟩
    have hpre : ∀ e : S, ∃ i : I, f i = e.1 := by
      intro e
      have he : e.1 ∈ I.attach.image f := himg.symm ▸ e.2
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp he
      exact ⟨i, hi⟩
    refine ⟨fun e => (Classical.choose (hpre e)).1, ?_, ?_⟩
    · intro e₁ e₂ hEq
      have h1 := Classical.choose_spec (hpre e₁)
      have h2 := Classical.choose_spec (hpre e₂)
      have hsub : Classical.choose (hpre e₁) = Classical.choose (hpre e₂) := Subtype.ext hEq
      apply Subtype.ext
      rw [← h1, ← h2, hsub]
    · intro e
      have hspec := Classical.choose_spec (hpre e)
      rw [← hspec]
      exact hmem (Classical.choose (hpre e))
  · rintro ⟨φ, hinj, hmem⟩
    let I : Finset ι := S.attach.image φ
    have hpre : ∀ i : I, ∃ e : S, φ e = i.1 := by
      intro i
      obtain ⟨e, _, he⟩ := Finset.mem_image.mp i.2
      exact ⟨e, he⟩
    let f : I → E := fun i => (Classical.choose (hpre i)).1
    refine ⟨I, f, ?_, ?_, ?_⟩
    · intro i₁ i₂ hEq
      have h1 := Classical.choose_spec (hpre i₁)
      have h2 := Classical.choose_spec (hpre i₂)
      have hsub : Classical.choose (hpre i₁) = Classical.choose (hpre i₂) := Subtype.ext hEq
      apply Subtype.ext
      rw [← h1, ← h2, hsub]
    · intro i
      have hspec := Classical.choose_spec (hpre i)
      rw [← hspec]
      exact hmem (Classical.choose (hpre i))
    · ext x
      simp only [Finset.mem_image, Finset.mem_attach, true_and]
      constructor
      · rintro ⟨i, rfl⟩
        exact (Classical.choose (hpre i)).2
      · intro hx
        have hi : φ ⟨x, hx⟩ ∈ I := Finset.mem_image.mpr ⟨⟨x, hx⟩, Finset.mem_attach _ _, rfl⟩
        refine ⟨⟨φ ⟨x, hx⟩, hi⟩, ?_⟩
        have hspec := Classical.choose_spec (hpre ⟨φ ⟨x, hx⟩, hi⟩)
        exact congrArg Subtype.val (hinj hspec)

private lemma isPartialTransversal_subset {E ι : Type*} [DecidableEq E] [DecidableEq ι]
    {F : ι → Finset E} {S T : Finset E} (hsub : T ⊆ S) (hS : IsPartialTransversal F S) :
    IsPartialTransversal F T := by
  rw [isPartialTransversal_iff_subtype] at hS ⊢
  obtain ⟨φ, hinj, hmem⟩ := hS
  refine ⟨fun e => φ ⟨e.1, hsub e.2⟩, ?_, fun e => hmem ⟨e.1, hsub e.2⟩⟩
  intro e₁ e₂ hEq
  exact Subtype.ext (congrArg (Subtype.val : S → E) (hinj hEq))

/-- König's Line Coloring Theorem for finite bipartite multigraphs: if `S` is a finite set of
edges with endpoints `f : E → L`, `g : E → R` such that every vertex in `L` and `R` has
degree at most `d` (`d > 0`), then `S` admits a proper `d`-edge-coloring. -/
private lemma konig_bipartite_edge_coloring {E L R : Type*}
    [DecidableEq E] [DecidableEq L] [DecidableEq R]
    {d : ℕ} (hd : 0 < d) (f : E → L) (g : E → R) (S : Finset E)
    (hL : ∀ u : L, (S.filter (fun e => f e = u)).card ≤ d)
    (hR : ∀ v : R, (S.filter (fun e => g e = v)).card ≤ d) :
    ∃ c : E → Fin d,
      (∀ e₁ ∈ S, ∀ e₂ ∈ S, f e₁ = f e₂ → c e₁ = c e₂ → e₁ = e₂) ∧
      (∀ e₁ ∈ S, ∀ e₂ ∈ S, g e₁ = g e₂ → c e₁ = c e₂ → e₁ = e₂) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => ⟨0, hd⟩, by simp, by simp⟩
  | @insert e₀ S' he₀ ih =>
    have hL' : ∀ u : L, (S'.filter (fun e => f e = u)).card ≤ d := by
      intro u
      exact (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert e₀ S'))).trans (hL u)
    have hR' : ∀ v : R, (S'.filter (fun e => g e = v)).card ≤ d := by
      intro v
      exact (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert e₀ S'))).trans (hR v)
    obtain ⟨c, hcL, hcR⟩ := ih hL' hR'
    let u₀ : L := f e₀
    let v₀ : R := g e₀
    have h_card_L : (S'.filter (fun e => f e = u₀)).card < d := by
      have h1 := hL u₀
      rw [Finset.filter_insert, if_pos rfl, Finset.card_insert_of_notMem (by simp [he₀])] at h1
      omega
    have h_card_R : (S'.filter (fun e => g e = v₀)).card < d := by
      have h1 := hR v₀
      rw [Finset.filter_insert, if_pos rfl, Finset.card_insert_of_notMem (by simp [he₀])] at h1
      omega
    have h_miss_L : ∃ α : Fin d, ∀ e ∈ S', f e = u₀ → c e ≠ α := by
      have hlt : ((S'.filter (fun e => f e = u₀)).image c).card < (Finset.univ : Finset (Fin d)).card := by
        calc
          ((S'.filter (fun e => f e = u₀)).image c).card
              ≤ (S'.filter (fun e => f e = u₀)).card := Finset.card_image_le
          _ < d := h_card_L
          _ = (Finset.univ : Finset (Fin d)).card := by simp
      obtain ⟨α, _, hα⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      refine ⟨α, fun e he hfe hce => hα ?_⟩
      exact Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨he, hfe⟩, hce⟩
    have h_miss_R : ∃ β : Fin d, ∀ e ∈ S', g e = v₀ → c e ≠ β := by
      have hlt : ((S'.filter (fun e => g e = v₀)).image c).card < (Finset.univ : Finset (Fin d)).card := by
        calc
          ((S'.filter (fun e => g e = v₀)).image c).card
              ≤ (S'.filter (fun e => g e = v₀)).card := Finset.card_image_le
          _ < d := h_card_R
          _ = (Finset.univ : Finset (Fin d)).card := by simp
      obtain ⟨β, _, hβ⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      refine ⟨β, fun e he hge hce => hβ ?_⟩
      exact Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨he, hge⟩, hce⟩
    obtain ⟨α, hα⟩ := h_miss_L
    obtain ⟨β, hβ⟩ := h_miss_R
    by_cases hαβ : α = β
    · subst hαβ
      refine ⟨Function.update c e₀ α, ?_, ?_⟩
      · intro e₁ he₁ e₂ he₂ hfEq hcEq
        rcases Finset.mem_insert.mp he₁ with rfl | he₁' <;>
        rcases Finset.mem_insert.mp he₂ with rfl | he₂'
        · rfl
        · exfalso
          have hne : e₂ ≠ e₁ := fun h => he₀ (h ▸ he₂')
          simp only [Function.update_self, Function.update_of_ne hne] at hcEq
          exact hα e₂ he₂' hfEq.symm hcEq.symm
        · exfalso
          have hne : e₁ ≠ e₂ := fun h => he₀ (h ▸ he₁')
          simp only [Function.update_self, Function.update_of_ne hne] at hcEq
          exact hα e₁ he₁' hfEq hcEq
        · have hne₁ : e₁ ≠ e₀ := fun h => he₀ (h ▸ he₁')
          have hne₂ : e₂ ≠ e₀ := fun h => he₀ (h ▸ he₂')
          simp only [Function.update_of_ne hne₁, Function.update_of_ne hne₂] at hcEq
          exact hcL e₁ he₁' e₂ he₂' hfEq hcEq
      · intro e₁ he₁ e₂ he₂ hgEq hcEq
        rcases Finset.mem_insert.mp he₁ with rfl | he₁' <;>
        rcases Finset.mem_insert.mp he₂ with rfl | he₂'
        · rfl
        · exfalso
          have hne : e₂ ≠ e₁ := fun h => he₀ (h ▸ he₂')
          simp only [Function.update_self, Function.update_of_ne hne] at hcEq
          exact hβ e₂ he₂' hgEq.symm hcEq.symm
        · exfalso
          have hne : e₁ ≠ e₂ := fun h => he₀ (h ▸ he₁')
          simp only [Function.update_self, Function.update_of_ne hne] at hcEq
          exact hβ e₁ he₁' hgEq hcEq
        · have hne₁ : e₁ ≠ e₀ := fun h => he₀ (h ▸ he₁')
          have hne₂ : e₂ ≠ e₀ := fun h => he₀ (h ▸ he₂')
          simp only [Function.update_of_ne hne₁, Function.update_of_ne hne₂] at hcEq
          exact hcR e₁ he₁' e₂ he₂' hgEq hcEq
    · -- Directed Kempe step on `L ⊕ R`: β-edges go L → R, α-edges go R → L.
      let dstep : L ⊕ R → L ⊕ R → Prop := fun x y =>
        (∃ e ∈ S', c e = β ∧ x = Sum.inl (f e) ∧ y = Sum.inr (g e)) ∨
        (∃ e ∈ S', c e = α ∧ x = Sum.inr (g e) ∧ y = Sum.inl (f e))
      let K : L ⊕ R → Prop := fun x => Relation.ReflTransGen dstep (Sum.inl u₀) x
      have hKu₀ : K (Sum.inl u₀) := Relation.ReflTransGen.refl
      have hKv₀ : ¬ K (Sum.inr v₀) := by
        intro hreach
        rcases Relation.ReflTransGen.cases_tail hreach with hEq | ⟨z, _, hstep⟩
        · exact Sum.inl_ne_inr hEq.symm
        · rcases hstep with ⟨e, he, hce, _, hge⟩ | ⟨e, _, _, _, hbad⟩
          · exact hβ e he (Sum.inr.inj hge).symm hce
          · exact Sum.inl_ne_inr hbad.symm
      have hK_beta : ∀ e ∈ S', c e = β → (K (Sum.inl (f e)) ↔ K (Sum.inr (g e))) := by
        intro e he hce
        constructor
        · intro h
          exact Relation.ReflTransGen.tail h (Or.inl ⟨e, he, hce, rfl, rfl⟩)
        · intro h
          rcases Relation.ReflTransGen.cases_tail h with hEq | ⟨z, hz, hstep⟩
          · exact False.elim (Sum.inl_ne_inr hEq.symm)
          · rcases hstep with ⟨e', he', hce', rfl, hge⟩ | ⟨e', _, _, _, hbad⟩
            · have heq : e' = e := hcR e' he' e he (Sum.inr.inj hge).symm (hce'.trans hce.symm)
              exact heq ▸ hz
            · exact False.elim (Sum.inl_ne_inr hbad.symm)
      have hK_alpha : ∀ e ∈ S', c e = α → (K (Sum.inl (f e)) ↔ K (Sum.inr (g e))) := by
        intro e he hce
        constructor
        · intro h
          rcases Relation.ReflTransGen.cases_tail h with hEq | ⟨z, hz, hstep⟩
          · exact False.elim (hα e he (Sum.inl.inj hEq) hce)
          · rcases hstep with ⟨e', _, _, _, hbad⟩ | ⟨e', he', hce', rfl, hfe⟩
            · exact False.elim (Sum.inl_ne_inr hbad)
            · have heq : e' = e := hcL e' he' e he (Sum.inl.inj hfe).symm (hce'.trans hce.symm)
              exact heq ▸ hz
        · intro h
          exact Relation.ReflTransGen.tail h (Or.inr ⟨e, he, hce, rfl, rfl⟩)
      let sw : Fin d → Fin d := fun k => if k = α then β else if k = β then α else k
      have hsw_inj : Function.Injective sw := by
        intro k₁ k₂ hEq
        by_cases h1α : k₁ = α <;> by_cases h1β : k₁ = β <;>
        by_cases h2α : k₂ = α <;> by_cases h2β : k₂ = β <;>
        simp_all [sw]
      let c' : E → Fin d := fun e => if K (Sum.inl (f e)) then sw (c e) else c e
      have hc'_R : ∀ e ∈ S', c' e = if K (Sum.inr (g e)) then sw (c e) else c e := by
        intro e he
        by_cases hceα : c e = α
        · simp [c', hK_alpha e he hceα]
        · by_cases hceβ : c e = β
          · simp [c', hK_beta e he hceβ]
          · simp [c', sw, hceα, hceβ]
      have hc'L : ∀ e₁ ∈ S', ∀ e₂ ∈ S', f e₁ = f e₂ → c' e₁ = c' e₂ → e₁ = e₂ := by
        intro e₁ he₁ e₂ he₂ hfEq hcEq
        by_cases hK : K (Sum.inl (f e₁))
        · have hK₂ : K (Sum.inl (f e₂)) := hfEq ▸ hK
          simp only [c', hK, hK₂, ↓reduceIte] at hcEq
          exact hcL e₁ he₁ e₂ he₂ hfEq (hsw_inj hcEq)
        · have hK₂ : ¬ K (Sum.inl (f e₂)) := hfEq ▸ hK
          simp only [c', hK, hK₂, ↓reduceIte] at hcEq
          exact hcL e₁ he₁ e₂ he₂ hfEq hcEq
      have hc'R : ∀ e₁ ∈ S', ∀ e₂ ∈ S', g e₁ = g e₂ → c' e₁ = c' e₂ → e₁ = e₂ := by
        intro e₁ he₁ e₂ he₂ hgEq hcEq
        rw [hc'_R e₁ he₁, hc'_R e₂ he₂] at hcEq
        by_cases hK : K (Sum.inr (g e₁))
        · have hK₂ : K (Sum.inr (g e₂)) := hgEq ▸ hK
          simp only [hK, hK₂, ↓reduceIte] at hcEq
          exact hcR e₁ he₁ e₂ he₂ hgEq (hsw_inj hcEq)
        · have hK₂ : ¬ K (Sum.inr (g e₂)) := hgEq ▸ hK
          simp only [hK, hK₂, ↓reduceIte] at hcEq
          exact hcR e₁ he₁ e₂ he₂ hgEq hcEq
      have hβ_u₀ : ∀ e ∈ S', f e = u₀ → c' e ≠ β := by
        intro e he hfe hce
        have hK : K (Sum.inl (f e)) := hfe.symm ▸ hKu₀
        simp only [c', hK, ↓reduceIte] at hce
        have hceα : c e = α := by
          have : sw (c e) = sw α := by simpa [sw] using hce
          exact hsw_inj this
        exact hα e he hfe hceα
      have hβ_v₀ : ∀ e ∈ S', g e = v₀ → c' e ≠ β := by
        intro e he hge hce
        rw [hc'_R e he] at hce
        have hK : ¬ K (Sum.inr (g e)) := hge.symm ▸ hKv₀
        simp only [hK, ↓reduceIte] at hce
        exact hβ e he hge hce
      refine ⟨Function.update c' e₀ β, ?_, ?_⟩
      · intro e₁ he₁ e₂ he₂ hfEq hcEq
        rcases Finset.mem_insert.mp he₁ with rfl | he₁' <;>
        rcases Finset.mem_insert.mp he₂ with rfl | he₂'
        · rfl
        · exfalso
          have hne : e₂ ≠ e₁ := fun h => he₀ (h ▸ he₂')
          simp only [Function.update_self, Function.update_of_ne hne] at hcEq
          exact hβ_u₀ e₂ he₂' hfEq.symm hcEq.symm
        · exfalso
          have hne : e₁ ≠ e₂ := fun h => he₀ (h ▸ he₁')
          simp only [Function.update_self, Function.update_of_ne hne] at hcEq
          exact hβ_u₀ e₁ he₁' hfEq hcEq
        · have hne₁ : e₁ ≠ e₀ := fun h => he₀ (h ▸ he₁')
          have hne₂ : e₂ ≠ e₀ := fun h => he₀ (h ▸ he₂')
          simp only [Function.update_of_ne hne₁, Function.update_of_ne hne₂] at hcEq
          exact hc'L e₁ he₁' e₂ he₂' hfEq hcEq
      · intro e₁ he₁ e₂ he₂ hgEq hcEq
        rcases Finset.mem_insert.mp he₁ with rfl | he₁' <;>
        rcases Finset.mem_insert.mp he₂ with rfl | he₂'
        · rfl
        · exfalso
          have hne : e₂ ≠ e₁ := fun h => he₀ (h ▸ he₂')
          simp only [Function.update_self, Function.update_of_ne hne] at hcEq
          exact hβ_v₀ e₂ he₂' hgEq.symm hcEq.symm
        · exfalso
          have hne : e₁ ≠ e₂ := fun h => he₀ (h ▸ he₁')
          simp only [Function.update_self, Function.update_of_ne hne] at hcEq
          exact hβ_v₀ e₁ he₁' hgEq hcEq
        · have hne₁ : e₁ ≠ e₀ := fun h => he₀ (h ▸ he₁')
          have hne₂ : e₂ ≠ e₀ := fun h => he₀ (h ▸ he₂')
          simp only [Function.update_of_ne hne₁, Function.update_of_ne hne₂] at hcEq
          exact hc'R e₁ he₁' e₂ he₂' hgEq hcEq

end MO336535Proof

theorem OMA.solution : type_of% @OMA.S_mo_336535.main := by
  classical
  intro E _ d m n A B S
  open OMA.S_mo_336535 in
  constructor
  · rintro ⟨X, hX, hU⟩
    -- Shrink X to pairwise disjoint subsets Y_k = X_k \ ⋃_{j < k} X_j
    let Y : Fin d → Finset E := fun k =>
      (X k).filter (fun e => ∀ j : Fin d, j < k → e ∉ X j)
    have hY_sub : ∀ k, Y k ⊆ X k := fun k => Finset.filter_subset _ _
    have hY_disj : ∀ k₁ k₂ e, e ∈ Y k₁ → e ∈ Y k₂ → k₁ = k₂ := by
      intro k₁ k₂ e h1 h2
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact (Finset.mem_filter.mp h2).2 k₁ hlt (hY_sub k₁ h1)
      · exact (Finset.mem_filter.mp h1).2 k₂ hgt (hY_sub k₂ h2)
    have hY_cover : ∀ e ∈ S, ∃ k : Fin d, e ∈ Y k := by
      intro e he
      rw [← hU, Finset.mem_biUnion] at he
      have hex : ∃ t : ℕ, ∃ ht : t < d, e ∈ X ⟨t, ht⟩ := by
        obtain ⟨k, _, hk⟩ := he
        exact ⟨k.1, k.2, hk⟩
      let t := Nat.find hex
      obtain ⟨ht, hXt⟩ := Nat.find_spec hex
      refine ⟨⟨t, ht⟩, Finset.mem_filter.mpr ⟨hXt, ?_⟩⟩
      intro j hj hXj
      exact Nat.find_min hex hj ⟨j.2, hXj⟩
    have h_part : ∀ {ι : Type} [DecidableEq ι] (F : ι → Finset E),
        (∀ k : Fin d, IsPartialTransversal F (X k)) →
        IsPartialTransversal (repeatFamily d F) S := by
      intro ι _ F hF
      have hFY : ∀ k : Fin d, ∃ φ : Y k → ι, Function.Injective φ ∧ ∀ e : Y k, e.1 ∈ F (φ e) :=
        fun k => (MO336535Proof.isPartialTransversal_iff_subtype F (Y k)).mp
          (MO336535Proof.isPartialTransversal_subset (hY_sub k) (hF k))
      let φk : ∀ k : Fin d, Y k → ι := fun k => Classical.choose (hFY k)
      have hφk_inj : ∀ k, Function.Injective (φk k) := fun k => (Classical.choose_spec (hFY k)).1
      have hφk_mem : ∀ k (e : Y k), e.1 ∈ F (φk k e) := fun k => (Classical.choose_spec (hFY k)).2
      rw [MO336535Proof.isPartialTransversal_iff_subtype]
      let idx : S → Fin d := fun e => Classical.choose (hY_cover e.1 e.2)
      have hidx : ∀ e : S, e.1 ∈ Y (idx e) := fun e => Classical.choose_spec (hY_cover e.1 e.2)
      refine ⟨fun e => (φk (idx e) ⟨e.1, hidx e⟩, idx e), ?_, ?_⟩
      · intro e₁ e₂ hEq
        have hk : idx e₁ = idx e₂ := congrArg Prod.snd hEq
        have h1 : φk (idx e₁) ⟨e₁.1, hidx e₁⟩ = φk (idx e₂) ⟨e₂.1, hidx e₂⟩ := congrArg Prod.fst hEq
        have hgen : ∀ (k₁ k₂ : Fin d) (hm₁ : e₁.1 ∈ Y k₁) (hm₂ : e₂.1 ∈ Y k₂),
            k₁ = k₂ → φk k₁ ⟨e₁.1, hm₁⟩ = φk k₂ ⟨e₂.1, hm₂⟩ → e₁.1 = e₂.1 := by
          rintro k₁ _ hm₁ hm₂ rfl hφ
          exact congrArg (Subtype.val : Y k₁ → E) (hφk_inj k₁ hφ)
        exact Subtype.ext (hgen (idx e₁) (idx e₂) (hidx e₁) (hidx e₂) hk h1)
      · intro e
        exact hφk_mem (idx e) ⟨e.1, hidx e⟩
    exact ⟨h_part A (fun k => (hX k).1), h_part B (fun k => (hX k).2)⟩
  · rintro ⟨hA, hB⟩
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · rw [MO336535Proof.isPartialTransversal_iff_subtype] at hA
      obtain ⟨φ, _, _⟩ := hA
      have hS : S = ∅ := by
        ext e
        simp only [Finset.notMem_empty, iff_false]
        intro he
        exact Fin.elim0 (φ ⟨e, he⟩).2
      subst hS
      exact ⟨fun k => Fin.elim0 k, fun k => Fin.elim0 k, by simp⟩
    · rw [MO336535Proof.isPartialTransversal_iff_subtype] at hA hB
      obtain ⟨φA, hφA_inj, hφA_mem⟩ := hA
      obtain ⟨φB, hφB_inj, hφB_mem⟩ := hB
      let f : E → Option (Fin m) := fun e => if he : e ∈ S then some (φA ⟨e, he⟩).1 else none
      let g : E → Option (Fin n) := fun e => if he : e ∈ S then some (φB ⟨e, he⟩).1 else none
      have hL : ∀ u : Option (Fin m), (S.filter (fun e => f e = u)).card ≤ d := by
        intro u
        cases u with
        | none =>
          have h0 : S.filter (fun e => f e = none) = ∅ := by
            ext e
            simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
            intro he
            simp [f, he]
          rw [h0, Finset.card_empty]
          exact Nat.zero_le d
        | some i =>
          let F_i := S.filter (fun e => f e = some i)
          have hcard : F_i.card ≤ (Finset.univ : Finset (Fin d)).card := by
            refine Finset.card_le_card_of_injOn
              (fun e => if he : e ∈ S then (φA ⟨e, he⟩).2 else ⟨0, hd⟩)
              (fun _ _ => Finset.mem_univ _) ?_
            intro e₁ he₁ e₂ he₂ h2
            have he₁S : e₁ ∈ S := (Finset.mem_filter.mp he₁).1
            have he₂S : e₂ ∈ S := (Finset.mem_filter.mp he₂).1
            have hf₁ : (φA ⟨e₁, he₁S⟩).1 = i := by
              have := (Finset.mem_filter.mp he₁).2
              simpa [f, he₁S] using this
            have hf₂ : (φA ⟨e₂, he₂S⟩).1 = i := by
              have := (Finset.mem_filter.mp he₂).2
              simpa [f, he₂S] using this
            have hsnd : (φA ⟨e₁, he₁S⟩).2 = (φA ⟨e₂, he₂S⟩).2 := by
              simpa [he₁S, he₂S] using h2
            have hpair : φA ⟨e₁, he₁S⟩ = φA ⟨e₂, he₂S⟩ := Prod.ext (hf₁.trans hf₂.symm) hsnd
            exact congrArg Subtype.val (hφA_inj hpair)
          simpa using hcard
      have hR : ∀ v : Option (Fin n), (S.filter (fun e => g e = v)).card ≤ d := by
        intro v
        cases v with
        | none =>
          have h0 : S.filter (fun e => g e = none) = ∅ := by
            ext e
            simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
            intro he
            simp [g, he]
          rw [h0, Finset.card_empty]
          exact Nat.zero_le d
        | some j =>
          let G_j := S.filter (fun e => g e = some j)
          have hcard : G_j.card ≤ (Finset.univ : Finset (Fin d)).card := by
            refine Finset.card_le_card_of_injOn
              (fun e => if he : e ∈ S then (φB ⟨e, he⟩).2 else ⟨0, hd⟩)
              (fun _ _ => Finset.mem_univ _) ?_
            intro e₁ he₁ e₂ he₂ h2
            have he₁S : e₁ ∈ S := (Finset.mem_filter.mp he₁).1
            have he₂S : e₂ ∈ S := (Finset.mem_filter.mp he₂).1
            have hg₁ : (φB ⟨e₁, he₁S⟩).1 = j := by
              have := (Finset.mem_filter.mp he₁).2
              simpa [g, he₁S] using this
            have hg₂ : (φB ⟨e₂, he₂S⟩).1 = j := by
              have := (Finset.mem_filter.mp he₂).2
              simpa [g, he₂S] using this
            have hsnd : (φB ⟨e₁, he₁S⟩).2 = (φB ⟨e₂, he₂S⟩).2 := by
              simpa [he₁S, he₂S] using h2
            have hpair : φB ⟨e₁, he₁S⟩ = φB ⟨e₂, he₂S⟩ := Prod.ext (hg₁.trans hg₂.symm) hsnd
            exact congrArg Subtype.val (hφB_inj hpair)
          simpa using hcard
      obtain ⟨c, hcL, hcR⟩ := MO336535Proof.konig_bipartite_edge_coloring hd f g S hL hR
      let X : Fin d → Finset E := fun k => S.filter (fun e => c e = k)
      refine ⟨X, ?_, ?_⟩
      · intro k
        constructor
        · rw [MO336535Proof.isPartialTransversal_iff_subtype]
          refine ⟨fun e => (φA ⟨e.1, (Finset.mem_filter.mp e.2).1⟩).1, ?_, ?_⟩
          · intro e₁ e₂ hEq
            have h1 := Finset.mem_filter.mp e₁.2
            have h2 := Finset.mem_filter.mp e₂.2
            have hfEq : f e₁.1 = f e₂.1 := by simp [f, h1.1, h2.1, hEq]
            exact Subtype.ext (hcL e₁.1 h1.1 e₂.1 h2.1 hfEq (h1.2.trans h2.2.symm))
          · intro e
            exact hφA_mem ⟨e.1, (Finset.mem_filter.mp e.2).1⟩
        · rw [MO336535Proof.isPartialTransversal_iff_subtype]
          refine ⟨fun e => (φB ⟨e.1, (Finset.mem_filter.mp e.2).1⟩).1, ?_, ?_⟩
          · intro e₁ e₂ hEq
            have h1 := Finset.mem_filter.mp e₁.2
            have h2 := Finset.mem_filter.mp e₂.2
            have hgEq : g e₁.1 = g e₂.1 := by simp [g, h1.1, h2.1, hEq]
            exact Subtype.ext (hcR e₁.1 h1.1 e₂.1 h2.1 hgEq (h1.2.trans h2.2.symm))
          · intro e
            exact hφB_mem ⟨e.1, (Finset.mem_filter.mp e.2).1⟩
      · ext e
        simp [X]
