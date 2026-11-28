import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_56200 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 11 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (274960062 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [4, 3]⟩, ⟨.not, [5]⟩, ⟨.and, [7, 6]⟩, ⟨.or, [5, 0]⟩, ⟨.not, [2]⟩, ⟨.and, [0, 5]⟩, ⟨.and, [9, 2]⟩, ⟨.or, [1, 11]⟩, ⟨.and, [13, 10]⟩, ⟨.or, [14, 8]⟩, ⟨.or, [12, 15]⟩], 16⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
