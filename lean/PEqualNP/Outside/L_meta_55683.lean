import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_55683 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 11 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6409661 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [0, 3]⟩, ⟨.or, [2, 6]⟩, ⟨.not, [6]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [1, 8]⟩, ⟨.not, [9]⟩, ⟨.and, [0, 5]⟩, ⟨.and, [7, 11]⟩, ⟨.or, [10, 13]⟩, ⟨.or, [14, 12]⟩, ⟨.or, [15, 12]⟩], 16⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
