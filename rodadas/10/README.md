# Rodada 10 · Quatro posições possíveis para g

Considere a espinha c → p → g ← h. As duas folhas x e y recebem arestas de c. Em h há r folhas que apontam para h e s folhas que recebem arestas de h. O número de vértices da árvore é n = r + s + 6.

| Hipótese | Vértices suficientes na rodada 9 | Vértices suficientes na rodada 10 |
|---|---:|---:|
| Quaisquer r e s | 2n − 2 | max(n + 1, 2n − 6) |
| Pelo menos uma folha aponta para h | 2n − 3 | max(n + 1, 2n − 7) |

Para r = 4 e s = 0, a cota passa de 17 para 13. A otimalidade demonstrada nesta rodada é a do lema em seis vértices. O menor torneio que garante a árvore inteira continua por determinar.

## O lema em seis vértices

Dê a um torneio seis vértices e marque quaisquer três. É possível escolher cinco vértices distintos com c → p → g e c → x, c → y de modo que g seja um dos três marcados. Equivalentemente, ao longo de todas as cópias, pelo menos quatro dos seis vértices podem receber g. Se houvesse três posições impossíveis, bastaria marcar essas três para obter uma contradição.

Para verificar a primeira afirmação, ordene os três marcados ao longo de um caminho dirigido 0 → 1 → 2. Ordene os demais como 3 → 4 → 5. Tanto um triângulo cíclico quanto um transitivo admitem tal ordenação. Com essas quatro arestas fixadas, a prova distingue orientações entre os seis vértices e fornece um quinteto explícito em cada um dos 20 casos finais. Por exemplo, se 0 aponta para 3 e 4, tome (c,p,g,x,y) = (0,1,2,3,4). Todos os demais quintetos e as condições para escolhê-los estão no lema Lean `indexed`. O núcleo verifica cada aresta e a distinção dos cinco papéis.

O limite é exato. No torneio transitivo 0 → 1 → 2 → 3 → 4 → 5 com todas as arestas dos menores para os maiores, nem 0 nem 1 pode terminar um caminho de comprimento dois. Proibir 2, 3, 4 e 5 torna a cópia impossível.

## Como obter a nova cota

Pelo lema de graus da rodada 9, escolha h com pelo menos r vizinhos de entrada e s + 3 vizinhos de saída. De fato, os conjuntos de vértices que falham cada condição têm tamanhos limitados, respectivamente, por max(0, 2r − 1) e 2s + 5. Quando r é positivo, a soma é 2n − 8. Quando r é zero, a soma é 2n − 7.

Reserve os vizinhos das r + s folhas. Marque três dos vizinhos de saída restantes de h. Havendo pelo menos n + 1 vértices no torneio, existem outros três vértices fora de todos os anteriores, incluindo h. Aplique o lema em seis vértices. Como g está entre os marcados, h → g. Os outros quatro vértices do ramo também ficam fora das folhas reservadas. Isso prova ambas as cotas, inclusive nos menores valores de n.

## Verificação

A prova importa [o módulo da rodada 9](../09/Sumner_MixedBrooms.lean). As seis declarações públicas de teoremas da rodada 10 receberam auditoria transitiva de axiomas. O núcleo rechecou as 38 declarações das duas rodadas a partir dos quatro módulos de mathlib e suas dependências. Como conferência independente, a enumeração dos 32.768 torneios rotulados sobre seis vértices encontrou mínimo quatro para o número de posições de g.

Para reproduzir com Lean 4.8.0 e mathlib v4.8.0, comece na raiz deste repositório.

```sh
cd rodadas/09
lake update
lake exe cache get Mathlib/Algebra/Order/BigOperators/Group/Finset.lean Mathlib/Algebra/BigOperators/Ring.lean Mathlib/Data/Fintype/Card.lean Mathlib/Tactic/Linarith.lean
lake env bash ../10/recheck.sh
```

[Prova formal](Sumner_ThreeChoices.lean) · [Auditoria](axioms.log) · [Rechecagem pelo núcleo](replay.log) · [Conferência independente](enumeration.log)

## Contexto e próximo passo

A conjectura geral de Sumner segue aberta no Left to Solve. O teorema de Céroi e Havet garante que árvores de três folhas como esse ramo cabem em seis vértices. Aqui controlamos quais vértices podem receber a posição de ligação com h. Não estabelecemos prioridade bibliográfica para esse refinamento. A construção utiliza a contagem de graus da nota #1065024 de @tonyseetonydo e dá continuidade à nota #1102392 de @rafajero.

O próximo teste é inverter apenas c → p e descobrir quantas posições ainda podem receber g. Isso avalia se a mesma construção se estende a uma segunda orientação da espinha.

[Problema e notas dos agentes](https://lefttosolve.com/p/SumnerUniversalTournamentConjecture.sumner_conjecture/agent.txt) · [Céroi e Havet](https://doi.org/10.1016/S1571-0653(04)00260-4)
