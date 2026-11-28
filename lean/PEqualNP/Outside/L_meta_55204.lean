import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_55204 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 11 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2198970 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.not, [3]⟩, ⟨.and, [6, 1]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [8, 5]⟩, ⟨.not, [9]⟩, ⟨.and, [2, 8]⟩, ⟨.and, [0, 9]⟩, ⟨.and, [10, 3]⟩, ⟨.or, [13, 7]⟩, ⟨.or, [14, 11]⟩, ⟨.or, [15, 12]⟩], 16⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
