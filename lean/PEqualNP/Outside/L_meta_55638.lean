import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_55638 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 11 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6375331 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.and, [2, 3]⟩, ⟨.or, [0, 5]⟩, ⟨.or, [7, 6]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [9, 4]⟩, ⟨.not, [10]⟩, ⟨.or, [9, 1]⟩, ⟨.not, [8]⟩, ⟨.and, [12, 13]⟩, ⟨.and, [0, 11]⟩, ⟨.or, [15, 14]⟩], 16⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
