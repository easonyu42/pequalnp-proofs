import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_57094 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2181299 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [1, 3]⟩, ⟨.or, [4, 2]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [8, 3]⟩, ⟨.or, [1, 0]⟩, ⟨.or, [9, 2]⟩, ⟨.or, [10, 8]⟩, ⟨.or, [5, 12]⟩, ⟨.and, [11, 13]⟩, ⟨.not, [14]⟩, ⟨.or, [10, 11]⟩, ⟨.and, [16, 15]⟩], 17⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
