import Target

theorem e8e8b_seg : primeSumSubsetCount (Finset.Icc (1 : ℤ) 1) 1 = 0 := by decide

theorem e8e8b_two : primeSumSubsetCount ({2} : Finset ℤ) 1 = 1 := by decide

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  have key := h 1 1 (by norm_num) (by norm_num) {2} (by rfl)
  rw [e8e8b_two] at key
  have hseg : primeSumSubsetCount (Finset.Icc (1 : ℤ) ((1 : ℕ) : ℤ)) 1 = 0 := e8e8b_seg
  rw [hseg] at key
  exact absurd key (by norm_num)
