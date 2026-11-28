import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_55751 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 11 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (12799805 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.not, [3]⟩, ⟨.or, [5, 4]⟩, ⟨.not, [1]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [3, 1]⟩, ⟨.and, [0, 8]⟩, ⟨.and, [7, 9]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [10, 13]⟩, ⟨.or, [12, 14]⟩, ⟨.or, [11, 15]⟩], 16⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
