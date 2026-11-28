import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_55691 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 11 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6475197 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [0, 3]⟩, ⟨.not, [4]⟩, ⟨.not, [6]⟩, ⟨.or, [8, 5]⟩, ⟨.or, [1, 9]⟩, ⟨.or, [0, 1]⟩, ⟨.not, [10]⟩, ⟨.and, [2, 7]⟩, ⟨.and, [11, 9]⟩, ⟨.or, [12, 14]⟩, ⟨.or, [13, 15]⟩], 16⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
