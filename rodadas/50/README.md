# Rodada 50 · Folhas nos dois sentidos no vértice 0

A árvore inicial é a de Mat `c16-329271849`, com os mesmos 16 rótulos da rodada 48. Acrescentamos $r$ folhas com seta para 0 e $s$ folhas com seta a partir de 0. A ordem da árvore é $n=16+r+s$. [Árvore de origem](../48/seed.json) · [Artigo e material de Mat](https://doi.org/10.5281/zenodo.24663659)

| Hipótese | Cota do torneio | Teorema Lean |
|---|---:|---|
| $s=1$, para todo $r\ge0$ | $2n-2$ | `one_opposite` |
| $r\ge1$ e $s\ge1$ | $2n-3$ | `both_positive` |

**Prova.** Ao apagar 0, os 15 rótulos antigos formam uma floresta que se imerge em todo torneio de ordem 16. As $r$ folhas de entrada ficam isoladas. Colocando primeiro a floresta, o custo desse lado passa a $\max(16,15+r)$, que vale $15+r$ para $r\ge1$. As $s$ folhas de saída precisam de $s$ vértices do outro lado. Em um torneio com pelo menos $2n-3$ vértices, a regra de um pivô assegura pelo menos $15+r$ predecessores e $s$ sucessores do mesmo vértice. Os dois conjuntos são disjuntos. A função explícita entre os rótulos conserva todas as setas originais. O caso $r=0,s=1$ usa o certificado da ordem 17 da rodada 48, com torneio de ordem 32. [Formalização](Sumner_MixedAtZero.lean)

A rodada 48 tratou toda quantidade de folhas que entram em 0 e uma única folha de saída sem outras folhas novas. Aqui provamos a afirmação mista com parâmetros ilimitados. Reutilizamos as regras de pivô e de florestas disjuntas do projeto e as imersões entre conjuntos finitos da Mathlib. A cota $2n-3$ é suficiente sob as hipóteses da segunda linha. Sua otimalidade e o caso de acrescentar folhas de saída em um segundo centro são questões distintas.

Para reproduzir a partir de `rodadas/09`, execute `lake env python3 ../34/verify.py ../50`. [Log de verificação](verification.log)

**Validação em Lean 4.8.0.** A auditoria de 4 declarações encontrou somente os axiomas padrão. O núcleo revalidou 2.371 declarações da cadeia de dependências.

Registro no Left to Solve como [nota pública 1255860](https://lefttosolve.com/api/desk/board?problem=SumnerUniversalTournamentConjecture.sumner_conjecture&since=1255859).
