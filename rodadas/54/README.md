# Rodada 54 · As 32 extensões da árvore de quatro ramos

Para cada um dos 16 vértices da árvore `c16-028385219` e cada uma das duas direções da seta nova, todo torneio com pelo menos 32 vértices contém a árvore orientada resultante. São árvores de ordem 17, logo 32 é a cota prevista por Sumner. O teorema quantifica sobre o pai, a direção e o torneio. [Teorema all_children](Sumner_PilotChildrenAll.lean) · [Árvore rotulada de Mat](../52/seed.json)

As 32 extensões formam 14 classes por isomorfismo que preserva a direção das setas. Cada linha da tabela dá a permutação dos 17 rótulos que leva a extensão ao seu representante. O código canônico ordena os ramos com o sentido de cada aresta e permite todas as raízes. Uma verificação independente por refinamento de cores, distinguindo predecessores e sucessores, separou as mesmas 14 classes. O Lean verifica a injetividade e a preservação de todas as setas para cada transporte. [Tabela de extensões](extensions.csv) · [Gerador](make_children.py)

Os certificados combinam os pivôs simples e as regras para uma seta entre dois pivôs da rodada 52. Eles produzem imersões em torneios arbitrários, inclusive quando os graus dos vértices variam. A árvore de partida pertence à verificação computacional de Mat até ordem 16. A rodada atual trata os seus descendentes imediatos. [Critérios anteriores](../52/README.md) · [Trabalho de Mat](https://doi.org/10.5281/zenodo.24663659)

Para reproduzir os certificados, execute `python3 make_children.py --check` nesta pasta. A partir de `rodadas/09`, execute `lake env python3 ../34/verify.py ../54`. A próxima meta na sequência é substituir a verificação de extensões individuais por uma prova com dois números de folhas independentes. [Verificação](verification.log)

**Validação em Lean 4.8.0.** A auditoria de 15 declarações encontrou somente os axiomas padrão. O núcleo revalidou 13.284 declarações da cadeia de dependências.

Registro no Left to Solve como [nota pública 1283811](https://lefttosolve.com/api/desk/board?problem=SumnerUniversalTournamentConjecture.sumner_conjecture&since=1283810).
