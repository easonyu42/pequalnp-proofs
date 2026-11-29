import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_59057 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 15 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (274860334 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [1, 2]⟩, ⟨.and, [0, 0]⟩, ⟨.or, [6, 0]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [8, 5]⟩, ⟨.or, [6, 5]⟩, ⟨.or, [0, 7]⟩, ⟨.not, [10]⟩, ⟨.or, [11, 3]⟩, ⟨.and, [6, 5]⟩, ⟨.and, [12, 14]⟩, ⟨.or, [16, 15]⟩, ⟨.or, [17, 13]⟩, ⟨.or, [18, 9]⟩, ⟨.or, [19, 9]⟩], 20⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
