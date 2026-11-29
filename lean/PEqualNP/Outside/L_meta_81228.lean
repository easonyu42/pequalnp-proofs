import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_81228 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 24 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 32131164144 (6 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [9, 7]⟩, ⟨.and, [5, 9]⟩, ⟨.or, [0, 4]⟩, ⟨.and, [2, 11]⟩, ⟨.or, [12, 6]⟩, ⟨.and, [14, 10]⟩, ⟨.and, [12, 3]⟩, ⟨.and, [2, 12]⟩, ⟨.and, [11, 14]⟩, ⟨.and, [6, 5]⟩, ⟨.or, [18, 15]⟩, ⟨.or, [8, 10]⟩, ⟨.or, [19, 20]⟩, ⟨.and, [5, 23]⟩, ⟨.and, [16, 4]⟩, ⟨.or, [25, 13]⟩, ⟨.or, [24, 27]⟩, ⟨.or, [16, 23]⟩, ⟨.or, [22, 21]⟩, ⟨.or, [30, 26]⟩, ⟨.or, [31, 17]⟩, ⟨.and, [1, 29]⟩, ⟨.or, [33, 28]⟩, ⟨.or, [32, 34]⟩], 35⟩, ?_, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2]
  · decide +kernel
  · decide
  · decide +kernel
