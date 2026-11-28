import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_56098 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 11 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (274877113 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [0, 4]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [2, 1]⟩, ⟨.and, [6, 8]⟩, ⟨.and, [2, 7]⟩, ⟨.or, [8, 0]⟩, ⟨.or, [9, 5]⟩, ⟨.and, [11, 5]⟩, ⟨.or, [12, 10]⟩, ⟨.not, [14]⟩, ⟨.or, [13, 15]⟩], 16⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
