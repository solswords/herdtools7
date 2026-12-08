func main() => integer
begin
    let selector = 0;
    let left = 4;
    let right = 8;
    var sink: integer = 0;
    if selector == 1 then
        sink = left;
    else
        sink = right;
    end;
    let merged = if selector == 0 then sink else left;
    let consumer = merged;
    return consumer;
end;
