import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_72016 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 21579235 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.and, [3, 6]⟩, ⟨.or, [2, 0]⟩, ⟨.or, [3, 2]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [9, 7]⟩, ⟨.and, [11, 5]⟩, ⟨.and, [12, 9]⟩, ⟨.not, [9]⟩, ⟨.and, [4, 14]⟩, ⟨.and, [1, 17]⟩, ⟨.or, [19, 13]⟩, ⟨.or, [20, 15]⟩, ⟨.or, [21, 10]⟩, ⟨.or, [16, 22]⟩, ⟨.or, [23, 18]⟩], 24⟩, ?_, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide
  · decide +kernel
