import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_55012 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 11 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2147493 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [1, 4]⟩, ⟨.or, [0, 5]⟩, ⟨.or, [7, 2]⟩, ⟨.or, [1, 0]⟩, ⟨.and, [6, 8]⟩, ⟨.or, [10, 3]⟩, ⟨.not, [11]⟩, ⟨.or, [7, 6]⟩, ⟨.not, [13]⟩, ⟨.and, [9, 12]⟩, ⟨.or, [14, 15]⟩], 16⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
