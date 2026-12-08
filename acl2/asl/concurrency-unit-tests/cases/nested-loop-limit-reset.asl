func main() => integer
begin
    var count: integer = 0;
    for i = 0 to 1 looplimit 2 do
        var j: integer = 0;
        while j < 1 looplimit 1 do
            count = count + i;
            j = j + 1;
        end;
    end;
    return count;
end;
