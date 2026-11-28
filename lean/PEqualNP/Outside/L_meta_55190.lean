import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_55190 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 11 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2198448 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [3, 1]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [0, 7]⟩, ⟨.and, [5, 1]⟩, ⟨.not, [8]⟩, ⟨.and, [4, 2]⟩, ⟨.and, [10, 6]⟩, ⟨.or, [9, 12]⟩, ⟨.or, [13, 11]⟩, ⟨.and, [7, 0]⟩, ⟨.or, [14, 15]⟩], 16⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
