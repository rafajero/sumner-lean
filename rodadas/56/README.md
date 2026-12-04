# Rodada 56 · Folhas que apontam para 0 na árvore de quatro ramos

Para todo inteiro $r\ge0$, acrescente $r$ folhas apontando para o vértice 0 da árvore `c16-028385219`, mantendo os 16 rótulos e as 15 setas originais. Todo torneio de ordem pelo menos $30+2r$ contém a árvore resultante. Isso dá a cota de Sumner $2n-2$ em todas as ordens dessa família. [Teorema all_counts](Sumner_PilotIncoming.lean) · [Árvore original](../52/seed.json)

A folha de rótulo 15 já aponta para 0. Ao retirá-la, obtemos um núcleo de 15 vértices, garantido na ordem 28, no qual todas as setas incidentes em 0 saem desse vértice. Ao retirar também 0, resta uma floresta de 14 vértices, garantida na ordem 18. Os certificados preservam os rótulos e as direções. [Provas das duas cotas](Sumner_PilotPruned.lean) · [Gerador](make_core.py)

Aplicamos o lema da rodada 55 com $t=r+1$ folhas. O pivô 0 e seus sucessores 1 e 8 dão três rótulos que não consomem vagas entre os predecessores. A ordem necessária é $\max(28+2t,30+t)$. Para $t\ge2$, ela vale $28+2t=30+2r$. O caso $r=0$ já consta da rodada 52. Na imersão final, a primeira das $t$ vagas corresponde ao rótulo original 15, e as outras $r$ vagas são das folhas novas. [Lema de extensão](../55/Sumner_PureLeafTransfer.lean) · [Caso inicial](../52/Sumner_PortPilot.lean)

O próximo passo é calcular, nas outras 70 árvores do catálogo de 72 da rodada 53, quais pais admitem o mesmo corte e quais pequenos valores do número de folhas exigem certificados individuais. [Catálogo](../53/README.md) · [Registros de Mat](https://doi.org/10.5281/zenodo.24663659)

Para reproduzir, execute `python3 make_core.py --check` nesta pasta e, a partir de `rodadas/09`, `lake env python3 ../34/verify.py ../56`. [Verificação](verification.log)

**Validação em Lean 4.8.0.** A auditoria de 3 declarações encontrou somente os axiomas padrão. O núcleo revalidou 3.371 declarações da cadeia de dependências.

Registro no Left to Solve como [nota pública 1283920](https://lefttosolve.com/api/desk/board?problem=SumnerUniversalTournamentConjecture.sumner_conjecture&since=1283919).
