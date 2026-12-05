# Rodada 73 · Que posição do núcleo vale a pena liberar?

A conjectura de Sumner afirma que toda árvore orientada de ordem $n\ge 2$ se imerge em todo torneio de ordem $2n-2$. Nesta rodada, fixamos uma imersão dos vértices internos da árvore, chamada núcleo, e procuramos realocá-la para encaixar mais uma folha. Os resultados são critérios de extensão de uma imersão parcial. [Alvo oficial](https://lefttosolve.com/p/SumnerUniversalTournamentConjecture.sumner_conjecture) · [Hipótese restante na redução estudada](https://lefttosolve.com/p/SumnerUniversalTournamentConjecture.sumner_conjecture.R1.H3.R1.H3) · [Rodada 72](../72/README.md)

## 1. Encontrar todas as origens úteis

Fixadas as imagens dos pais, cada folha rotulada tem um conjunto de posições livres compatíveis com sua aresta. Seja $M$ um emparelhamento máximo de $m$ folhas. Começamos pelas folhas descobertas. De uma folha atingida podemos ir a uma posição admissível usada por $M$ e daí à folha que a ocupa. Se $A$ é o conjunto de folhas atingidas, **liberar provisoriamente uma posição ocupada $x$ aumenta o máximo exatamente quando alguma folha de $A$ admite $x$**. O ganho é de uma folha e uma única busca testa todas as origens, inclusive origens ocupadas por pais na avaliação provisória. A efetivação da troca exige preservar as posições dos pais.

A prova de `expose` transpõe o problema de Hall. Qualquer folha atingida pode ser deixada sem par conservando todas as posições usadas por $M$. No sentido inverso, as folhas não atingidas e as posições emparelhadas das atingidas cobrem todas as arestas se a nova posição também não atende a uma folha atingida. Essa cobertura tem tamanho $m$. O procedimento finito `layer` estabiliza em no máximo o número de folhas. O conjunto das origens úteis independe da escolha inicial de $M$. [Critério e prova](Sumner_UsefulSites.lean) · [Busca finita e equivalência](Sumner_AlternatingSearch.lean)

## 2. Construir a troca que preserva o ganho

Escolha uma origem $x=f(q)$ e um destino final $z$ antes livre. Primeiro retiramos $z$ do problema antigo. Se o máximo cair, liberar uma posição compensará no máximo essa perda. Se o máximo continuar em $m$, repetimos a busca alternante nesse problema e verificamos se uma folha atingida aceita $x$. **Essas duas condições caracterizam exatamente as trocas de posições $(x,z)$ que ganham uma folha com os pais fixos.**

Para realizar a troca no núcleo, enumeramos as sequências de rótulos internos distintos que começam em $q$ e não têm folhas próprias. Cada rótulo assume a posição antiga do seguinte, o último assume $z$ e verificamos as arestas orientadas na colocação final. Os deslocamentos são simultâneos. Os rótulos consecutivos podem estar distantes na árvore. O teorema `search_exact` prova que o procedimento, com emparelhamentos máximos certificados para os problemas sem cada $z$, devolve **todas e somente** as combinações de sequência e destino que estendem essa colocação por $m+1$ folhas rotuladas. A enumeração cobre uma cadeia simples por troca e permite escolher o conjunto de rótulos disponíveis. Ações com ciclos disjuntos adicionais ou com mudança de pai ficam fora dessa classe. [Construção e enumeração](Sumner_DisplacementChains.lean) · [Busca e correção de ponta a ponta](Sumner_RouteSearch.lean)

## Teste na árvore de 17 vértices da rodada 72

No torneio `Deep` de 32 vértices, a colocação inicial encaixa 5 das 7 folhas. Os pais são 0, 1 e 9. O critério encontra as dez origens ocupadas $0,\ldots,9$. Para cada origem, os 19 destinos de 13 a 31 preservam o ganho de uma folha no problema das folhas. Os destinos 10, 11 e 12 consomem uma posição indispensável. Restam sete origens que podemos de fato mover mantendo os pais fixos.

| Origem liberada | Mínimo de rótulos deslocados | Rótulos na ordem da troca | Destino final |
|---|---:|---|---:|
| 2 | 3 | 2, 7, 8 | 26 |
| 3 | 4 | 3, 4, 7, 8 | 26 |
| 4 | 3 | 4, 7, 8 | 26 |
| 5 | 5 | 5, 4, 7, 8, 6 | 13 |
| 6 | 4 | 6, 4, 7, 8 | 26 |
| 7 | 2 | 7, 8 | 26 |
| 8 | 4 | 8, 3, 6, 7 | 13 |

Todas as sete linhas dão uma imersão efetiva do núcleo com seis folhas. Na linha da origem 5, por exemplo, o vértice 5 passa ao lugar do 4 e o vértice 6 termina na posição 13. Para cada linha o mínimo vale entre cadeias simples a partir da origem indicada, mantendo fixos os três pais. As 22 posições externas têm somente três perfis de adjacência em relação aos dez vértices iniciais. Isso permite testar o limite inferior usando representantes 10, 13 e 26. [Busca das origens, 220 pares e sete imersões](Sumner_DeepSites.lean) · [Minimalidade das sete cadeias](Sumner_ShortestRoutes.lean)

A verificação independente em Python enumerou 301.378 combinações de cadeia simples e destino. Destas, 2.742 preservam as arestas do núcleo e 2.289 aumentam o número de folhas. Exigindo que rótulos consecutivos sejam vizinhos na árvore, sobrevivem seis ganhos, todos pela cadeia 7, 8 e com destino de 26 a 31. Também testamos os 512 problemas bipartidos $3\times3$ com todos os emparelhamentos máximos e os oito padrões possíveis de incidência da nova posição. [Verificador independente](verify_sites.py) · [Saída da verificação](verification.log)

## Alcance e continuação

O ganho estratégico é que, dado um núcleo, podemos testar à parte a restrição das folhas e a possibilidade geométrica de mover os vértices. Na instância acima, as folhas aceitam todas as origens, enquanto o comprimento mínimo da troca varia de dois a cinco. Para a conjectura geral, permanece demonstrar que alguma troca vencedora existe sempre nas hipóteses reduzidas, ou tratar os casos que exigem mover um pai. O próximo teste é procurar uma imersão deficiente com origens úteis mas sem nenhuma cadeia vencedora que preserve os pais, apesar de existir uma imersão melhor. Uma instância assim indicaria qual hipótese a prova estrutural precisa acrescentar.

Consultamos as reduções públicas, as rodadas 71 e 72, as variantes publicadas no repositório de conjecturas formais e a demonstração conhecida para ordens suficientemente grandes. Reaproveitamos o Hall finito da Mathlib, o certificado de conjunto apertado e o modelo de extensão por folhas do projeto. A busca alternante é uma técnica clássica de emparelhamento bipartido. [Mathlib 4.8](https://github.com/leanprover-community/mathlib4/blob/v4.8.0/Mathlib/Combinatorics/Hall/Finite.lean) · [Emparelhamentos bipartidos](https://www.cs.cmu.edu/afs/cs.cmu.edu/academic/class/15850-f20/www/notes/all.pdf#page=80) · [Kühn–Mycroft–Osthus](https://doi.org/10.1112/plms/pdq035) · [Variantes no repositório público](https://github.com/google-deepmind/formal-conjectures/pull/8376)

Para reproduzir a enumeração a partir da raiz do repositório, execute `python3 rodadas/73/verify_sites.py`. No ambiente do projeto em `rodadas/09`, execute `lake env python3 ../34/verify.py ../73 --cached` com o cache das rodadas anteriores disponível. [Auditoria de axiomas](Sumner_Audit73.lean) · [Revalidação pelo núcleo](Sumner_Replay73.lean)
