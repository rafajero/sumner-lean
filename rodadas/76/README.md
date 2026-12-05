# Rodada 76 · Uma troca que precisa de um ciclo

Uma árvore orientada de **13 vértices**, num torneio de **24**, tem uma colocação inicial que admite seis das sete folhas. Mantendo fixos os três pais, há exatamente **15** colocações do núcleo que completam a árvore. Todas liberam a posição 4 e trocam os rótulos 1 e 3 entre si. A obstrução de Hall reúne folhas de **dois pais**. O exemplo satisfaz as restrições da etapa H3. O alvo do projeto é a imersão de toda árvore orientada de ordem $n\ge 2$ em todo torneio de ordem $2n-2$. [Conjectura](https://lefttosolve.com/p/SumnerUniversalTournamentConjecture.sumner_conjecture) · [Etapa H3](https://lefttosolve.com/p/SumnerUniversalTournamentConjecture.sumner_conjecture.R1.H3.R1.H3)

## Duas listas calculadas no tabuleiro original

Fixadas as imagens dos pais, seja $r(U)$ o tamanho de um emparelhamento máximo entre as folhas rotuladas e as posições livres $U$. Se uma troca libera $x\notin U$ e passa a ocupar $z\in U$, então

$$
r((U\setminus\{z\})\cup\{x\})>r(U)\quad\Longleftrightarrow\quad
r(U\cup\{x\})>r(U)\ \text{ e }\ r(U\setminus\{z\})=r(U).
$$

Portanto, os pares que ganham uma folha formam um produto cartesiano no problema de emparelhamento. Verificamos depois quais pares uma imersão legal do núcleo consegue realizar. A prova usa um emparelhamento máximo que evita $z$ quando retirar $z$ preserva o máximo. Suas posições emparelhadas são as mesmas antes e depois da retirada. Isso conserva exatamente as folhas alcançadas pela busca alternante. O resultado vale em qualquer déficit e também para incidências que dependam de $x$. `improving_pairs` prova o produto e `one_site_gain` trata diretamente duas imersões com pais fixos. [Prova em Lean](Sumner_IndependentSites.lean) · [Busca alternante da rodada 73](../73/Sumner_UsefulSites.lean)

## A instância e a obstrução

O caminho interno tem setas $1\to0, 2\to1, 2\to3, 3\to4, 4\to5$. As folhas são $0\to6, 0\to7, 8\to0, 9\to2, 5\to10, 5\to11, 12\to5$. Na imersão inicial, cada rótulo interno $i$ ocupa $i$. Fixamos os pais 0, 2 e 5. A numeração das folhas da árvore vai de 6 a 12. No tabuleiro Lean, a folha $6+i$ recebe o índice $i$. [Rótulos e torneio](Sumner_ForcedCycle13.lean)

| Grupo de folhas | Posições livres iniciais | Um emparelhamento após a troca |
|---|---|---|
| 6 e 7, que recebem setas de 0 | 6 e 7 | 4 e 6 |
| 10 e 11, que recebem setas de 5 | 6, 7 e 8 | 7 e 8 |

Os dois grupos, juntos, têm quatro folhas para três posições. O Lean demonstra que esse é o **único subconjunto deficiente** entre todos os subconjuntos das sete folhas. No teste das folhas, liberar 0, 2 ou 4 dá ganho e tomar qualquer destino de 9 a 23 conserva o máximo antigo. As posições 0 e 2 pertencem a pais fixos. Assim, entre os rótulos móveis resta exatamente a origem 4, de grau dois no núcleo, com 15 destinos. [Conjunto deficiente, origens e destinos em Lean](Sumner_ForcedScreen.lean)

O vértice 2 do torneio tem vizinhos de saída 0, 1 e 3. Como 0 está fixo, os rótulos 1 e 3 precisam ocupar, em alguma ordem, as posições 1 e 3. Se 3 fica na própria posição, seus vizinhos de saída são 0, 4 e 5. Os pais já ocupam 0 e 5, o que obriga 4 a ficar na própria posição. Se 1 e 3 trocam entre si, a posição de 4 pode ser qualquer $z$ de 9 a 23. Para cada um desses destinos temos uma imersão completa rotulada. Por exemplo, para $z=9$, as imagens dos 13 rótulos em ordem são

```text
0, 3, 2, 1, 9, 5, 4, 6, 10, 11, 7, 8, 12
```

`completion_iff` classifica as colocações finais admitindo todas as reatribuições das folhas. `no_legal_chain` mostra que até uma troca legal de uma posição com os pais fixos precisa do ciclo $1\leftrightarrow3$, mesmo antes de exigir ganho nas folhas. `cycle_unavoidable` usa diretamente a componente da cadeia aberta definida na rodada 75. [Classificação em Lean](Sumner_ForcedCycle13.lean) · [Critério da cadeia e dos ciclos](../75/README.md)

## Verificação e alcance

O Lean certifica a conexão e a aciclicidade da árvore, as sete folhas, a exclusão do núcleo conectado de quatro vértices da redução, as orientações do torneio, o grau de saída 3 da posição 0 e a condição de corte após qualquer deleção de até um vértice. Os vértices 0 e 5 da árvore têm ambos grau de entrada dois e de saída dois. O critério dos graus obrigaria um núcleo de quatro a conter ambos, a distância cinco. No torneio, uma ordem hamiltoniana com os atalhos de cada deleção fornece os certificados de corte. [Hipóteses estruturais em Lean](Sumner_ForcedProfile.lean)

O Lean 4.8.0 compilou os quatro módulos. A auditoria de 31 teoremas encontrou somente axiomas padrão, e o kernel revalidou 99 declarações. [Auditoria de axiomas](Sumner_Audit76.lean) · [Rechecagem do kernel](Sumner_Replay76.lean)

Uma enumeração independente percorreu as 7.980 injeções do núcleo que fixam os pais, incluindo as que alteram várias posições ocupadas. Encontrou 16 colocações legais, a inicial e as 15 completas. Das 270 cadeias simples possíveis com esses pais, nenhuma preserva todas as arestas. Outros 12.288 testes cobrem todos os 512 tabuleiros bipartidos rotulados de tamanho 3 por 3, as oito incidências de uma nova posição e os três destinos. O programa compara o emparelhamento por caminhos aumentantes com as deficiências dos subconjuntos de folhas. [Verificador independente](verify_exchange.py) · [Log de compilação e auditoria](verification.log)

A interpretação por matroides transversais é clássica. Consultamos a construção de Oxley, a biblioteca de Hall da Mathlib 4.8.0, a prova pública de redução e as rodadas 71–75. Os resultados aqui registrados são a especialização ao tabuleiro de folhas do projeto e a instância rotulada com ciclo inevitável sob os filtros de H3. A conjectura geral permanece aberta. Para avançar na direção de um lema de existência, o próximo alvo é identificar quando uma obstrução mínima de dois pais admite um reparo com uma cadeia e **no máximo um ciclo**. [Oxley, §11.2](https://www.math.ens.psl.eu/~benoist/refs/Oxley.pdf#page=429) · [Hall na Mathlib](https://github.com/leanprover-community/mathlib4/blob/v4.8.0/Mathlib/Combinatorics/Hall/Finite.lean) · [Redução H3](https://lefttosolve.com/p/SumnerUniversalTournamentConjecture.sumner_conjecture.R1.H3.R1.H3)

```sh
python rodadas/34/verify.py rodadas/76 --cached
python rodadas/76/verify_exchange.py
```
