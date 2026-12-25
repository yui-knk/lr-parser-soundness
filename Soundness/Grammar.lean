inductive Symbol (Terminal NonTerminal : Type) where
  | T (t : Terminal)
  | NT (nt : NonTerminal)
  deriving DecidableEq, Repr

structure Production (Terminal NonTerminal : Type) where
  lhs : NonTerminal
  rhsRev : List (Symbol Terminal NonTerminal)
  deriving Repr

structure Grammar where
  Terminal : Type
  NonTerminal : Type
  ProductionId : Type
  prod : ProductionId → Production Terminal NonTerminal

abbrev Grammar.Sym (G: Grammar) :=
  Symbol G.Terminal G.NonTerminal
