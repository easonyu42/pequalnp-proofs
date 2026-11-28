import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_55493 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 11 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (4311102 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [1, 5]⟩, ⟨.or, [6, 3]⟩, ⟨.or, [0, 3]⟩, ⟨.not, [6]⟩, ⟨.and, [4, 8]⟩, ⟨.or, [10, 2]⟩, ⟨.and, [0, 7]⟩, ⟨.and, [9, 11]⟩, ⟨.and, [5, 1]⟩, ⟨.or, [12, 13]⟩, ⟨.or, [15, 14]⟩], 16⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
