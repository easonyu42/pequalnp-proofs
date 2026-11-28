import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_55685 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 11 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6442303 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [2, 1]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [4, 3]⟩, ⟨.or, [5, 4]⟩, ⟨.or, [3, 2]⟩, ⟨.and, [7, 8]⟩, ⟨.and, [1, 9]⟩, ⟨.not, [11]⟩, ⟨.or, [12, 0]⟩, ⟨.and, [13, 10]⟩, ⟨.or, [15, 14]⟩], 16⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
