import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_80118 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 24 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 25190399418 (6 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [11, 7]⟩, ⟨.or, [2, 10]⟩, ⟨.or, [0, 8]⟩, ⟨.or, [1, 9]⟩, ⟨.and, [6, 13]⟩, ⟨.and, [13, 14]⟩, ⟨.or, [13, 14]⟩, ⟨.or, [15, 2]⟩, ⟨.or, [18, 6]⟩, ⟨.and, [15, 18]⟩, ⟨.or, [19, 20]⟩, ⟨.and, [5, 20]⟩, ⟨.and, [5, 7]⟩, ⟨.and, [4, 22]⟩, ⟨.and, [3, 22]⟩, ⟨.and, [22, 12]⟩, ⟨.or, [16, 25]⟩, ⟨.or, [28, 21]⟩, ⟨.or, [17, 24]⟩, ⟨.or, [27, 30]⟩, ⟨.or, [26, 24]⟩, ⟨.or, [32, 31]⟩, ⟨.or, [29, 33]⟩, ⟨.or, [34, 23]⟩], 35⟩, ?_, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2]
  · decide +kernel
  · decide
  · decide +kernel
