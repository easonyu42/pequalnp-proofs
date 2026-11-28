import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_56951 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2180652 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [5, 2]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [6, 4]⟩, ⟨.not, [8]⟩, ⟨.and, [4, 1]⟩, ⟨.or, [1, 7]⟩, ⟨.not, [11]⟩, ⟨.and, [12, 6]⟩, ⟨.or, [9, 0]⟩, ⟨.and, [7, 14]⟩, ⟨.or, [15, 13]⟩, ⟨.or, [16, 10]⟩], 17⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
