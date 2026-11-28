import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_56919 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2165301 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.and, [4, 2]⟩, ⟨.or, [6, 3]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [2, 0]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [5, 1]⟩, ⟨.or, [9, 8]⟩, ⟨.and, [12, 10]⟩, ⟨.or, [0, 7]⟩, ⟨.not, [13]⟩, ⟨.and, [14, 15]⟩, ⟨.or, [16, 11]⟩], 17⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
