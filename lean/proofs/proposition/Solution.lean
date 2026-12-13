import Target

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  obtain ⟨k, hk⟩ := h 3 (by norm_num) (by norm_num)
  have h3 : (1 : ℚ) = ((3 : ℤ) * k : ℤ) := by
    simpa [somosVolume] using hk
  have hk_int : (3 : ℤ) * k = 1 := by
    exact_mod_cast h3.symm
  omega
