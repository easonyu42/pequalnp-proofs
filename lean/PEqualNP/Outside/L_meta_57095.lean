import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_57095 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2181303 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [0, 1]⟩, ⟨.or, [5, 1]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [3, 9]⟩, ⟨.or, [8, 10]⟩, ⟨.or, [2, 6]⟩, ⟨.not, [11]⟩, ⟨.and, [13, 14]⟩, ⟨.not, [12]⟩, ⟨.or, [16, 15]⟩], 17⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
