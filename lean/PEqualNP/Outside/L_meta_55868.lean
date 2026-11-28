import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_55868 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 11 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270583726 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [5, 1]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [2, 3]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 0]⟩, ⟨.and, [10, 9]⟩, ⟨.or, [11, 5]⟩, ⟨.not, [13]⟩, ⟨.or, [7, 14]⟩, ⟨.or, [15, 12]⟩], 16⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
