import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_56920 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2165302 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [2, 4]⟩, ⟨.or, [6, 5]⟩, ⟨.or, [0, 7]⟩, ⟨.not, [8]⟩, ⟨.and, [2, 4]⟩, ⟨.and, [3, 9]⟩, ⟨.and, [0, 7]⟩, ⟨.or, [5, 0]⟩, ⟨.and, [13, 1]⟩, ⟨.or, [14, 11]⟩, ⟨.or, [12, 10]⟩, ⟨.or, [15, 16]⟩], 17⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
