import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_55941 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 11 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270649517 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [4, 2]⟩, ⟨.not, [5]⟩, ⟨.or, [0, 3]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [9, 8]⟩, ⟨.or, [7, 1]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [0, 11]⟩, ⟨.and, [10, 12]⟩, ⟨.not, [14]⟩, ⟨.and, [15, 13]⟩], 16⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
