import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_55930 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 11 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270585013 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [1, 4]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [0, 7]⟩, ⟨.or, [3, 2]⟩, ⟨.and, [6, 10]⟩, ⟨.or, [9, 5]⟩, ⟨.or, [12, 11]⟩, ⟨.not, [13]⟩, ⟨.and, [8, 5]⟩, ⟨.or, [15, 14]⟩], 16⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
