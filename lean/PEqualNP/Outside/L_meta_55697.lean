import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_55697 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 11 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6492093 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [2, 5]⟩, ⟨.not, [6]⟩, ⟨.and, [1, 0]⟩, ⟨.or, [4, 5]⟩, ⟨.not, [8]⟩, ⟨.and, [7, 3]⟩, ⟨.and, [2, 9]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [11, 12]⟩, ⟨.and, [13, 10]⟩, ⟨.or, [14, 15]⟩], 16⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
