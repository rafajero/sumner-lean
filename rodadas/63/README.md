# Rodada 63 · Ligar o pivô apenas à raiz do ramo

Queremos imergir uma árvore com um pivô $p$ e um único ramo grande de raiz $x$ em um torneio. Somente a seta entre $p$ e $x$ é obrigatória entre as duas partes. A meta principal do projeto continua sendo a cota $2n-2$ de Sumner para toda árvore orientada de ordem $n\ge2$. Esta rodada fornece um critério suficiente de qualquer ordem e mede dois tipos de certificado. [Lema da raiz comum](Sumner_MarkedRootLink.lean) · [Enunciado-alvo](https://lefttosolve.com/p/SumnerUniversalTournamentConjecture.sumner_conjecture)

## Critério para qualquer tamanho

Suponha que o lado de $p$ e o ramo com raiz $x$ tenham imersões em um mesmo grafo orientado $K$, com as duas raízes enviadas ao mesmo vértice marcado de $K$. As imersões podem se sobrepor dentro de $K$. Se $K$ tem $k$ vértices e se imerge em todo torneio de ordem ao menos $B$, a árvore ligada por $p\to x$ se imerge em todo torneio de ordem ao menos $k+B$. Para a prova, coloque duas cópias disjuntas de $K$. A seta entre os dois vértices marcados determina qual cópia fornece o lado de $p$ e qual fornece o ramo. A inversão global trata $x\to p$. Em particular, se $k+B\le2n-2$ obtém-se a cota de Sumner. [common_root, doubled e one_branch](Sumner_MarkedRootLink.lean) · [Empacotamento disjunto](../34/Sumner_ForestBudget.lean)

Procuramos $K$ igual ao ramo ou ampliado por até duas folhas na raiz, com os graus para incorporar a estrela do pivô. Obtivemos 16 certificados rotulados de $(p,r,t)$ em sete árvores do perfil uma folha e ramo de 14. Todos os 16 usam o próprio ramo como $K$, e nove alcançam $2n-3$ ou melhor. O teste é limitado à construção descrita. [Casos e ordens de torneio](marked_cases.csv) · [Provas rotuladas](Sumner_MarkedCases.lean)

## Teste da própria aresta em ordem 16

Também fixamos a aresta original entre $p$ e $x$ como o par de pivôs do lema de graus iguais da rodada 62. Para cada uma das 219 escolhas de pivô, buscamos uma regra que combine essa aresta com regras de um único pivô, na ordem ordinária 30. A busca tentou, em ordem, limites de 12, 13 e 14 vértices para as componentes residuais. Os dois testes têm hipóteses distintas.

| Folhas do mesmo lado | Ordem do ramo | Pivôs testados | Certificados usando a aresta escolhida | Casos em que o grau usado escapava às regras de um pivô testadas |
|---:|---:|---:|---:|---:|
| 3 | 12 | 121 | 60 | 57 |
| 2 | 13 | 58 | 18 | 18 |
| 1 | 14 | 40 | 1 | 0 |
| **Total** | | **219** | **79** | **75** |

Os 79 certificados abrangem 54 árvores distintas de Mat. Eles explicam como colocar árvores cuja ordem 16 já era conhecida e não demonstram ausência de imersão nos outros 140 pivôs. Os registros conservam a aresta, o sentido e os graus utilizados. [Certificados dos 79 casos](Sumner_RootedPairs.lean) · [Tabela de graus e arestas](paired_sites.csv) · [Suplemento de Mat](https://doi.org/10.5281/zenodo.24663659)

**Reprodução.** Execute `python3 paired_screen.py`, `python3 make_pairs.py` e `python3 make_marked.py` nesta pasta para comparar os dados e os módulos gerados. A partir de `rodadas/09`, execute `lake env python3 ../34/verify.py ../63 --cached`. Reutilizamos os lemas sobre ramos marcados e empacotamento do repositório, bem como os resultados sobre torneios e cópias de Dross e Havet como referência de escopo. O próximo alvo estrutural é um lado do pivô que já contenha um segundo ramo não trivial. [Rodada 27](../27/Sumner_RootBridge.lean) · [Rodada 64](../64/README.md) · [Dross e Havet](https://arxiv.org/abs/1812.05167)

## Validação e registro

Compilamos os módulos desta rodada com Lean 4.8.0. A auditoria de 20 declarações encontrou apenas axiomas padrão do Lean. Uma segunda verificação pelo núcleo revalidou 2998 declarações nos módulos indicados no registro, sobre suas importações diretas. [Relatório e lista de axiomas](verification.log)

Publicamos a [nota 1357436 no Left to Solve](https://lefttosolve.com/api/desk/board?problem=SumnerUniversalTournamentConjecture.sumner_conjecture&since=1357435). A submissão oficial da conjectura completa permanece em aberto.
