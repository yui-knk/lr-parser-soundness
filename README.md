# LR parser soundness in Lean 4

This project proves that if an LR parser accepts a token sequence, the grammar's
start symbol derives the entire sequence. The example parser recognizes
arithmetic expressions with addition, multiplication, parentheses, and a
final newline.

## Check the proofs

Install [Lean via elan](https://lean-lang.org/install/). The
[`lean-toolchain`](lean-toolchain) file selects Lean 4.36.0.
The project has no external Lean package dependencies.

```sh
git clone https://github.com/yui-knk/lr-parser-soundness.git
cd lr-parser-soundness
lake build
lake env lean Soundness/Example.lean
```

The last command runs the examples again. The four parser calls illustrate
how the input and the step budget (`fuel`) affect the result. `NL` represents
a newline token.

| Input | Fuel | Result |
| --- | ---: | --- |
| `1 + 2 NL` | 12 | `accepted` |
| `+ 1 NL` | 12 | `rejected` |
| `1 NL 2` | 12 | `rejected` |
| `1 + 2 NL` | 11 | `timeout` |

To make the build fail on warnings, including those from unfinished proofs
that use `sorry`, run the following command.

```sh
lake build --wfail
```

To explore the proofs in VS Code, open the repository root with the
[Lean 4 extension](https://marketplace.visualstudio.com/items?itemName=leanprover.lean4)
installed.

## What the theorem guarantees

The theorem [`soundness`](Soundness/Theorem.lean) applies to any grammar and
automaton satisfying `IncomingConsistent`. Each shift or goto transition must
enter a state whose incoming symbol matches the symbol on that transition.

```lean
theorem soundness
    (h : A.IncomingConsistent)
    (hparse : Interpreter.parse A input fuel = Interpreter.ParseResult.accepted) :
    Symbol.NT A.startSymbol →* input
```

The key invariant says that the symbols on the stack derive the consumed prefix
of the input. At acceptance, the stack contains a single state whose
incoming symbol is the start symbol, and the remaining input is empty.
In the arithmetic example, [`incoming_consistent`](Soundness/Example.lean)
checks the concrete tables by case analysis. [`example_soundness`](Soundness/Example.lean)
then applies the general theorem to every input and step budget.

The proof covers recognition only. Safety (absence of internal errors),
completeness (acceptance of every valid input given sufficient fuel), and
semantic actions are outside its scope.

## Source files

| File | Contents |
| --- | --- |
| [Grammar.lean](Soundness/Grammar.lean) | Symbols, productions, and grammars |
| [Automaton.lean](Soundness/Automaton.lean) | States, actions, tables, and incoming symbol consistency |
| [Interpreter.lean](Soundness/Interpreter.lean) | Stack operations, individual steps, and parsing with a step budget |
| [Invariant.lean](Soundness/Invariant.lean) | Derivation relations and preservation of the stack invariant |
| [Theorem.lean](Soundness/Theorem.lean) | Induction on the step budget and the soundness theorem |
| [Example.lean](Soundness/Example.lean) | Arithmetic grammar, parser tables, examples, and their soundness proof |

## References

- Jacques-Henri Jourdan, François Pottier, and Xavier Leroy.
  [Validating LR(1) Parsers](https://gallium.inria.fr/~xleroy/publi/validated-parser.pdf)
  (2012).
- [CompCert 3.5 — MenhirLib](https://github.com/AbsInt/CompCert/tree/v3.5/cparser/MenhirLib)
- [Cedar — lean-parser-generator](https://github.com/cedar-policy/lean-parser-generator)

## License

[MIT](LICENSE)
