import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_80414 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 66451975798 (6 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [5, 1]⟩, ⟨.or, [4, 12]⟩, ⟨.or, [7, 13]⟩, ⟨.or, [10, 8]⟩, ⟨.or, [2, 11]⟩, ⟨.or, [16, 15]⟩, ⟨.or, [14, 17]⟩, ⟨.and, [0, 18]⟩, ⟨.and, [12, 6]⟩, ⟨.or, [10, 16]⟩, ⟨.and, [14, 21]⟩, ⟨.and, [18, 3]⟩, ⟨.or, [19, 22]⟩, ⟨.and, [9, 18]⟩, ⟨.and, [5, 8]⟩, ⟨.or, [20, 24]⟩, ⟨.or, [27, 26]⟩, ⟨.or, [23, 28]⟩, ⟨.or, [25, 29]⟩], 30⟩, ?_, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2]
  · decide +kernel
  · decide
  · decide +kernel
