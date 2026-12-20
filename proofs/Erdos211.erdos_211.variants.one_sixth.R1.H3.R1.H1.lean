import OMAReductions.R_Erdos211_erdos_211_variants_one_sixth_R1_H3_R1

-- Step Erdos211.erdos_211.variants.one_sixth.R1.H3.R1.H1: hypothesis H1 of reduction Erdos211.erdos_211.variants.one_sixth.R1.H3.R1
-- Credit: @VashaTS
-- H1 := with at most three points of s on every line, the sum of (r - 3)(r + 2) over the
--       determined lines (r the number of points on the line) is at most 0.

-- A determined line is a line, so it carries r ≤ 3 points: r - 3 ≤ 0 and r + 2 ≥ 0, and every
-- summand is non-positive.
theorem OMA.solution : OMA.R_Erdos211_erdos_211_variants_one_sixth_R1_H3_R1.H1 := by
  intro s _ hmax
  apply Finset.sum_nonpos
  intro L hL
  have h3 := hmax L (Erdos211.isLine_of_mem_determinedLines hL)
  have h3' := (Nat.cast_le (α := ℝ)).mpr h3
  push_cast at h3'
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
