# Rodada 77 · Dois ciclos obrigatórios e um caso em que é preciso mover um pai

A conjectura de Sumner pede a imersão de toda árvore orientada de ordem $n\ge2$ em todo torneio de ordem $2n-2$. Com a mesma árvore de 17 vértices, construímos dois torneios de 32 que satisfazem as restrições da etapa H3. Em ambos, falta uma folha na colocação inicial do núcleo. No primeiro, todo reparo que mantém os pais fixos exige duas transposições. No segundo, qualquer imersão completa muda a posição de pelo menos um dos quatro pais inicialmente escolhidos. Mudar só o pai 0 basta. [Alvo](https://lefttosolve.com/p/SumnerUniversalTournamentConjecture.sumner_conjecture) · [Enunciado de H3](https://lefttosolve.com/p/SumnerUniversalTournamentConjecture.sumner_conjecture.R1.H3.R1.H3)

| Com as imagens dos quatro pais fixadas | Primeiro torneio | Segundo torneio |
|---|---:|---:|
| Máximo inicial de folhas entre as oito | 7 | 7 |
| Pares de posições que ganham uma folha no teste de emparelhamento | 20 | 20 |
| Colocações legais do núcleo, incluindo a inicial | 24 | 4 |
| Colocações do núcleo que se estendem à árvore inteira | 20 | 0 |

## Quando um ciclo basta

Numa troca de uma posição ocupada, os deslocamentos se decompõem em uma cadeia aberta e ciclos disjuntos. Se há $k$ ciclos não triviais fora da cadeia e no máximo $m$ rótulos podem mudar de posição, então

$$
2k+1\le m.
$$

De cada ciclo escolhemos um rótulo que se move e o sucessor que ocupa a mesma componente. Os $2k$ rótulos escolhidos são distintos. A cadeia fornece outro rótulo, o da posição liberada. Assim, até quatro rótulos móveis garantem no máximo um ciclo, sempre que houver um reparo de uma posição. A necessidade de dois ciclos é possível já com cinco rótulos móveis. `cycle_budget` e `at_most_one_of_four` aplicam-se a imersões arbitrárias, sem hipótese sobre a árvore ou o torneio. [Prova e identificação das componentes de uma transposição](Sumner_CycleBudget.lean)

## Por que são necessários dois ciclos

O núcleo da árvore é o caminho de 0 a 8. As arestas são $1\to0, 2\to1, 2\to3, 3\to4, 5\to4, 6\to5, 6\to7, 7\to8$. Os pais 0 e 8 têm, cada um, duas folhas que recebem setas dele e uma folha que aponta para ele. Os pais 2 e 6 têm uma folha que aponta para cada um. O núcleo começa na numeração identidade. O único grupo deficiente reúne as quatro folhas 9, 10, 14 e 15, que disputam os três sítios 9, 10 e 11. Os rótulos da árvore e as posições do torneio têm numerações independentes. A única origem móvel útil é o vértice 4, de grau dois. Os destinos que preservam o máximo inicial são os vinte de 12 a 31. [Árvore e torneio](Sumner_DoubleGate.lean) · [Obstrução de Hall](Sumner_DoubleHall.lean) · [Teste independente de origem e destino](Sumner_DoubleSites.lean)

O pai 2 força o par de rótulos 1 e 3 a ocupar as posições 1 e 3. Analogamente, o pai 6 reserva as posições 5 e 7 para os rótulos 5 e 7. Para mover o rótulo 4 a um destino externo, as imagens de 3 e 5 precisam ambas apontar para esse destino. Isso obriga as duas trocas $1\leftrightarrow3$ e $5\leftrightarrow7$. `two_cycles_unavoidable` identifica as duas componentes e demonstra que são disjuntas entre si e da cadeia, para quaisquer extremos de uma troca legal. Isto vale inclusive para os três destinos de 9 a 11, onde a troca preserva o núcleo e ainda falta uma folha. `completion_iff` classifica todas as colocações do núcleo que comportam as oito folhas. [Classificação em Lean](Sumner_DoubleHall.lean)

## O que muda quando um pai pode sair

No segundo torneio, invertemos apenas as vinte arestas $1\to z$, com $12\le z\le31$. Nenhuma delas toca uma posição de pai. `same_candidates` identifica os conjuntos de candidatos folha por folha para **todo** conjunto de posições livres. Assim, todas as contagens de Hall com os quatro pais fixos coincidem nos dois torneios.

Toda imersão completa que preservasse esses pais no segundo torneio também seria uma imersão no primeiro. Pela classificação do primeiro, precisaria pôr o rótulo 3 na posição 1 e o rótulo 4 em algum $z\ge12$. A aresta $3\to4$ da árvore exigiria exatamente $1\to z$, que foi invertida. `no_pinned_copy` exclui **qualquer** recolocação do núcleo com esses pais, incluindo as que alteram várias posições ocupadas. Ao mover o pai 0 para 9 e manter os outros oito rótulos internos na posição inicial, obtemos a cópia abaixo, na ordem dos 17 rótulos. [Impossibilidade e cópia completa verificadas em Lean](Sumner_FixedParents.lean)

```text
9, 1, 2, 3, 4, 5, 6, 7, 8, 12, 13, 0, 14, 15, 10, 11, 16
```

## Verificação e próximo passo

O Lean 4.8.0 compilou os seis módulos. A auditoria dos 37 teoremas encontrou apenas axiomas padrão e o kernel revalidou 122 declarações lógicas. As provas estruturais certificam a conexidade e a aciclicidade da árvore, a contagem de folhas, a exclusão do núcleo conectado de quatro vértices e as hipóteses sobre os torneios. Ambos admitem uma mesma ordem hamiltoniana com os atalhos necessários para cada deleção de um vértice. O verificador independente percorre as 11.793.600 injeções do núcleo com os pais fixos em **cada** torneio. [Perfil de H3](Sumner_DoubleProfile.lean) · [Enumeração independente](verify_double_cycle.py) · [Dependências dos teoremas](Sumner_Audit77.lean) · [Rechecagem do kernel](Sumner_Replay77.lean) · [Log de verificação](verification.log)

A construção parte do critério de componentes da rodada 75 e do exemplo de um ciclo da rodada 76. Consultamos o registro público do problema, a redução H3, os lemas de suporte e decomposição de ciclos da Mathlib e a literatura sobre árvores em torneios. A cota de suporte decorre da contagem usual em permutações. A contribuição para a estratégia de Hall é a realização do limiar de cinco rótulos sob H3 e o par de torneios com testes de folhas idênticos e resultados diferentes. [Rodada 75](../75/README.md) · [Rodada 76](../76/README.md) · [Mathlib 4.8](https://github.com/leanprover-community/mathlib4/blob/v4.8.0/Mathlib/GroupTheory/Perm/Cycle/Basic.lean) · [Kühn, Mycroft e Osthus](https://doi.org/10.1112/plms/pdq035) · [Árvores com muitas folhas em torneios](https://www.sciencedirect.com/science/article/pii/S0095895624000844)

A conjectura e a etapa H3 seguem abertas. O próximo alvo é um critério de reparo que permita mover um pai com folhas nos dois sentidos. Ao escolher uma nova imagem para esse pai, mudam as duas classes de folhas ligadas a ele e o conjunto de posições livres. As demais folhas podem ser reatribuídas. A rodada 71 já trata trocas de pais sob hipóteses orientadas mais restritas. [Rodada 71](../71/README.md)

```sh
python rodadas/34/verify.py rodadas/77 --cached
python rodadas/77/verify_double_cycle.py
```
