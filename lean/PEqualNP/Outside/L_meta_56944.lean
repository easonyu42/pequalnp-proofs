import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_56944 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2180515 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [3, 2]⟩, ⟨.or, [2, 1]⟩, ⟨.and, [0, 5]⟩, ⟨.and, [3, 7]⟩, ⟨.or, [5, 9]⟩, ⟨.and, [4, 7]⟩, ⟨.and, [6, 0]⟩, ⟨.or, [11, 8]⟩, ⟨.or, [10, 12]⟩, ⟨.or, [4, 14]⟩, ⟨.not, [15]⟩, ⟨.or, [13, 16]⟩], 17⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
