import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_55212 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 11 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2213561 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [1, 2]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [0, 2]⟩, ⟨.not, [6]⟩, ⟨.and, [8, 7]⟩, ⟨.and, [9, 4]⟩, ⟨.or, [10, 5]⟩, ⟨.or, [12, 11]⟩, ⟨.and, [10, 9]⟩, ⟨.not, [13]⟩, ⟨.or, [14, 15]⟩], 16⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
