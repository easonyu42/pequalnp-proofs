import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_55421 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 11 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (4296509 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [2, 3]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [2, 3]⟩, ⟨.not, [1]⟩, ⟨.and, [6, 4]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [11, 1]⟩, ⟨.and, [0, 9]⟩, ⟨.or, [12, 13]⟩, ⟨.or, [8, 10]⟩, ⟨.or, [15, 14]⟩], 16⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
