import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_57101 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2181677 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [0, 1]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [1, 8]⟩, ⟨.or, [7, 1]⟩, ⟨.not, [10]⟩, ⟨.or, [9, 5]⟩, ⟨.and, [2, 11]⟩, ⟨.and, [6, 7]⟩, ⟨.not, [12]⟩, ⟨.or, [14, 15]⟩, ⟨.or, [13, 16]⟩], 17⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
