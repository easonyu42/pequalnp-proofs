import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_55866 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 11 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270583209 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [4, 1]⟩, ⟨.and, [4, 2]⟩, ⟨.and, [6, 3]⟩, ⟨.or, [8, 0]⟩, ⟨.or, [7, 9]⟩, ⟨.or, [6, 2]⟩, ⟨.not, [11]⟩, ⟨.or, [10, 5]⟩, ⟨.and, [9, 12]⟩, ⟨.not, [13]⟩, ⟨.or, [14, 15]⟩], 16⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
