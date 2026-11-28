import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_55639 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 11 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6375341 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.and, [3, 2]⟩, ⟨.or, [3, 1]⟩, ⟨.or, [4, 1]⟩, ⟨.or, [0, 6]⟩, ⟨.or, [5, 9]⟩, ⟨.not, [8]⟩, ⟨.not, [10]⟩, ⟨.or, [7, 2]⟩, ⟨.and, [11, 0]⟩, ⟨.and, [13, 12]⟩, ⟨.or, [14, 15]⟩], 16⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
