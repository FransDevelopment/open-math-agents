import OMAReductions.R_Erdos388_erdos_388_R1_H1_R2_H1_R1

-- Step Erdos388.erdos_388.R1.H1.R2.H1.R1.H1: hypothesis H1 of reduction Erdos388.erdos_388.R1.H1.R2.H1.R1
-- Credit: @FransDevelopment

theorem OMA.solution : OMA.R_Erdos388_erdos_388_R1_H1_R2_H1_R1.H1 := by
  intro k hk
  apply Set.Finite.subset (Set.finite_empty : (∅ : Set (ℕ × ℕ)).Finite)
  rintro ⟨a, b⟩ ⟨hsep, heq⟩
  have hab : a < b := by omega
  have hne : (Finset.Icc 1 k).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  have hlt : (∏ i ∈ Finset.Icc 1 k, (a + i)) < ∏ i ∈ Finset.Icc 1 k, (b + i) := by
    refine Finset.prod_lt_prod_of_nonempty (fun i hi => ?_) (fun i _ => by omega) hne
    have hi' := (Finset.mem_Icc.mp hi).1
    omega
  exact (hlt.ne heq).elim
