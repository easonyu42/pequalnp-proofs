import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_55378 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 11 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2346681 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [0, 2]⟩, ⟨.and, [2, 0]⟩, ⟨.or, [7, 1]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [6, 9]⟩, ⟨.and, [9, 8]⟩, ⟨.not, [8]⟩, ⟨.not, [10]⟩, ⟨.and, [12, 6]⟩, ⟨.or, [14, 13]⟩, ⟨.or, [15, 11]⟩], 16⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
