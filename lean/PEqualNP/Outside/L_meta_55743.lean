import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_55743 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 11 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6524478 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.not, [5]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [7, 0]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [0, 10]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [7, 10]⟩, ⟨.or, [12, 13]⟩, ⟨.or, [14, 11]⟩], 15⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
