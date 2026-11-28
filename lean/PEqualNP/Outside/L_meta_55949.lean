import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_55949 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 11 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270650157 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [1, 0]⟩, ⟨.or, [5, 3]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [8, 5]⟩, ⟨.or, [2, 7]⟩, ⟨.or, [6, 7]⟩, ⟨.not, [9]⟩, ⟨.not, [11]⟩, ⟨.and, [6, 10]⟩, ⟨.or, [12, 13]⟩, ⟨.or, [15, 14]⟩], 16⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
